/-
The definition sumsetCounting is adapted from Google DeepMind,
FormalConjectures/ErdosProblems/432.lean.
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache 2.0.
See docs/LICENSE-FormalConjectures.txt and NOTICE.md.
-/

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Card
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Coprime sumsets. Balance and a power saving in additive energy

Large.force_balance, Large.power_gap and Large.energy_saving are unconditional.
Lower.l1_of_raw needs prime estimates. No solution of the full problem is claimed.
-/

/-! ## Erdos432Sieve -/

section

/-!
# Fixed coprime sumsets and growth bounds (Erdős problem 432)

https://www.erdosproblems.com/432

The unconditional results in Sift include davis and dominate_subpower.
The unrestricted classification from_F_L1 assumes
FiniteSieve and L1Sieve. Their analytic proofs are not formalized.
The latter implies PatternSieve via from_l1 and to_patterns.
Compare Inspect.lean for the full signatures.
-/

/-! ## 1. The sumset and its growth -/

section
namespace Erdos432
open Filter
open scoped Pointwise

noncomputable def sumsetCounting (A B : Set ℕ) (n : ℕ) : ℕ :=
  ((A + B) ∩ Set.Icc 1 n).ncard

def Valid (A B : Set ℕ) : Prop :=
  A.Infinite ∧ B.Infinite ∧ (A + B).Pairwise Nat.Coprime

noncomputable def growth (A B : Set ℕ) (n : ℕ) : ℝ := sumsetCounting A B n

noncomputable def gauge (k n : ℕ) : ℝ := (n : ℝ) / Real.log n ^ k
end Erdos432
end

/-! ## 2. Finding arbitrarily late columns -/

section
namespace Erdos432
abbrev Pattern := Finset ℕ
abbrev Event := Set Pattern

/-- The finite-additivity properties of a limit of pattern distributions.
No sigma-additivity or measure extension theorem is required. -/
structure Law where
  mass : Event → ℝ
  empty : mass ∅ = 0
  mono : Monotone mass
  bound : ∀ S, mass S ≤ 1
  add : ∀ S T, mass (S ∪ T) + mass (S ∩ T) = mass S + mass T

def hits (K : Pattern) : Event := {P | ∃ b ∈ K, b ∈ P}
def containsAll (F : Pattern) : Event := {P | F ⊆ P}

def Law.live (μ : Law) (S : Event) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ K : Pattern, (∀ b ∈ K, n < b) ∧
    ε < μ.mass (S ∩ hits K)

namespace Law
variable {μ : Law} {S T : Event}

theorem live.positive (h : μ.live S) : 0 < μ.mass S := by
  obtain ⟨_,hε,H⟩ := h
  obtain ⟨_,_,hm⟩ := H 0
  exact (hε.trans hm).trans_le (μ.mono Set.inter_subset_left)

theorem live.mono (h : μ.live S) (hst : S ⊆ T) : μ.live T := by
  obtain ⟨ε,hε,H⟩ := h
  refine ⟨ε,hε,fun n => ?_⟩
  obtain ⟨K,hK,hm⟩ := H n
  exact ⟨K,hK,hm.trans_le (μ.mono fun _ hp => ⟨hst hp.1,hp.2⟩)⟩

theorem live.split (h : μ.live (S ∪ T)) : μ.live S ∨ μ.live T := by
  by_contra hno
  obtain ⟨hs,ht⟩ := not_or.mp hno
  unfold live at hs ht
  push_neg at hs ht
  obtain ⟨ε,hε,H⟩ := h
  obtain ⟨n,hn⟩ := hs (ε/2) (by linarith)
  obtain ⟨m,hm⟩ := ht (ε/2) (by linarith)
  obtain ⟨K,hK,hp⟩ := H (max n m)
  have ha := hn K (fun b hb => lt_of_le_of_lt (le_max_left _ _) (hK b hb))
  have hb := hm K (fun b hb => lt_of_le_of_lt (le_max_right _ _) (hK b hb))
  rw [Set.union_inter_distrib_right] at hp
  have hc := μ.add (S ∩ hits K) (T ∩ hits K)
  have hd : 0 ≤ μ.mass ((S ∩ hits K) ∩ (T ∩ hits K)) :=
    μ.empty ▸ μ.mono (Set.empty_subset _)
  linarith

theorem live.hit {K : Pattern} (h : μ.live (S ∩ hits K)) :
    ∃ b ∈ K, μ.live (S ∩ {P : Pattern | b ∈ P}) := by
  induction K using Finset.induction_on with
  | empty =>
    have hh := h.positive
    simp [hits,μ.empty] at hh
  | @insert b K _ ih =>
    have he : S ∩ hits (insert b K) =
        (S ∩ {P : Pattern | b ∈ P}) ∪ (S ∩ hits K) := by
      ext
      simp [hits,and_or_left]
    rw [he] at h
    rcases h.split with h'|h'
    · exact ⟨b,Finset.mem_insert_self _ _,h'⟩
    · obtain ⟨a,ha,hp⟩ := ih h'
      exact ⟨a,Finset.mem_insert_of_mem ha,hp⟩

/-- Approximate the supremum of the mass of a finite union of late hits.
This allows an arbitrarily late single bit to be fixed permanently. -/
theorem live.next {F : Pattern} (h : μ.live (containsAll F)) (n : ℕ) :
    ∃ b : ℕ, n < b ∧ μ.live (containsAll (insert b F)) := by
  let S := containsAll F
  let D := {t : ℝ | ∃ K : Pattern, (∀ b ∈ K, n < b) ∧ t = μ.mass (S ∩ hits K)}
  have db : BddAbove D := by
    refine ⟨1,?_⟩
    rintro _ ⟨K,_,rfl⟩
    exact μ.bound _
  have dne : D.Nonempty := ⟨_,∅,by simp,rfl⟩
  obtain ⟨ε,hε,H⟩ := h
  obtain ⟨_,⟨K,hK,rfl⟩,hval⟩ :=
    exists_lt_of_lt_csSup dne (show sSup D - ε/2 < sSup D by linarith)
  have hl : μ.live (S ∩ hits K) := by
    refine ⟨ε/2,by linarith,fun m => ?_⟩
    obtain ⟨J,hJ,hv⟩ := H (max n m)
    refine ⟨J,fun b hb => lt_of_le_of_lt (le_max_right _ _) (hJ b hb),?_⟩
    have hub : μ.mass (S ∩ hits K ∪ S ∩ hits J) ≤ sSup D := by
      apply le_csSup db
      refine ⟨K ∪ J,?_,?_⟩
      · intro b hb
        rcases Finset.mem_union.mp hb with hb|hb
        · exact hK b hb
        · exact (le_max_left _ _).trans_lt (hJ _ hb)
      · congr 1
        ext
        simp [hits,or_and_right,exists_or,and_or_left]
    have hcap : μ.mass ((S ∩ hits K) ∩ (S ∩ hits J)) ≤ μ.mass ((S ∩ hits K) ∩ hits J) :=
      μ.mono fun _ hp => ⟨hp.1,hp.2.2⟩
    change ε < μ.mass (S ∩ hits J) at hv
    linarith [μ.add (S ∩ hits K) (S ∩ hits J)]
  obtain ⟨b,hb,hb'⟩ := hl.hit
  refine ⟨b,hK _ hb,hb'.mono ?_⟩
  intro P hp
  exact Finset.insert_subset hp.2 hp.1

end Law
end Erdos432
end

/-! ## 3. Infinite construction from a table -/

section
namespace Erdos432
open Filter
open scoped Pointwise
/-- Local input from a table of reserved patterns. The candidates themselves
need not be a coprime grid. Only one new column at a time is protected. -/
structure Table (h : ℕ → ℝ) where
  μ : Law
  rows : Set ℕ
  initial : μ.live (containsAll ∅)
  late : ∀ (R F : Finset ℕ), (R : Set ℕ) ⊆ rows →
    ((R : Set ℕ) + (F : Set ℕ)).Pairwise Nat.Coprime →
    ∃ L : ℕ, ∀ b : ℕ, L < b → 0 < μ.mass (containsAll (insert b F)) →
      ((R : Set ℕ) + (↑(insert b F) : Set ℕ)).Pairwise Nat.Coprime
  blocks : ∀ (F : Finset ℕ), F.Nonempty → 0 < μ.mass (containsAll F) →
    ∀ L : ℕ, ∃ n > L, ∃ U : Finset ℕ, U.Nonempty ∧ (U : Set ℕ) ⊆ rows ∧
      (L : ℝ) * h n < U.card ∧
      ∀ a ∈ U, L < a ∧ ∀ b ∈ F, Nat.Prime (a+b) ∧ a+b ≤ n

namespace Table
variable {h : ℕ → ℝ} (t : Table h)

structure State where
  R : Finset ℕ
  F : Finset ℕ
  mem : (R : Set ℕ) ⊆ t.rows
  live : t.μ.live (containsAll F)
  cop : ((R : Set ℕ) + (F : Set ℕ)).Pairwise Nat.Coprime
  pos : ∀ b ∈ F, 0 < b

def start : t.State :=
  ⟨∅,∅,by simp,t.initial,by simp,by simp⟩

theorem insertRows {R U F : Finset ℕ} {L : ℕ}
    (hp : ∀ b ∈ F, 0 < b)
    (hc : ((R : Set ℕ) + (F : Set ℕ)).Pairwise Nat.Coprime)
    (hb : ∀ a ∈ R, ∀ b ∈ F, a+b ≤ L)
    (hu : ∀ a ∈ U, L < a ∧ ∀ b ∈ F, Nat.Prime (a+b)) :
    ((↑(R ∪ U) : Set ℕ) + (F : Set ℕ)).Pairwise Nat.Coprime := by
  intro x hx y hy hne
  obtain ⟨a,ha,b,hb',rfl⟩ := Set.mem_add.mp hx
  obtain ⟨c,hc',d,hd,rfl⟩ := Set.mem_add.mp hy
  rcases Finset.mem_union.mp ha with ha|ha <;>
    rcases Finset.mem_union.mp hc' with hc'|hc'
  · exact hc (Set.mem_add.mpr ⟨a,ha,b,hb',rfl⟩)
      (Set.mem_add.mpr ⟨c,hc',d,hd,rfl⟩) hne
  · rw [Nat.coprime_comm, (hu c hc').2 d hd |>.coprime_iff_not_dvd]
    have := hp b hb'
    have := hb a ha b hb'
    have := (hu c hc').1
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · rw [((hu a ha).2 b hb').coprime_iff_not_dvd]
    have := hp d hd
    have := hb c hc' d hd
    have := (hu a ha).1
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · exact (Nat.coprime_primes ((hu a ha).2 b hb') ((hu c hc').2 d hd)).mpr hne

theorem count_rows {A B : Set ℕ} {n b : ℕ} (U : Finset ℕ) (hu : (↑U : Set ℕ) ⊆ A)
    (hb : b ∈ B) (hp : 0 < b) (hmax : ∀ a ∈ U, a+b ≤ n) :
    U.card ≤ sumsetCounting A B n := by
  have hi : Set.InjOn (fun a => a+b) (↑U : Set ℕ) := fun _ _ _ _ he => Nat.add_right_cancel he
  have hin : ∀ a ∈ (↑U : Set ℕ), a+b ∈ ((A+B) ∩ Set.Icc 1 n) := by
    intro a ha
    exact ⟨Set.mem_add.mpr ⟨a,hu ha,b,hb,rfl⟩,by omega,hmax _ ha⟩
  simpa [sumsetCounting] using Set.ncard_le_ncard_of_injOn (fun a => a+b) hin hi
    ((Set.finite_Icc 1 n).inter_of_right (A+B))

theorem step (s : t.State) (k : ℕ) :
    ∃ s' : t.State, s.R ⊆ s'.R ∧ s.F ⊆ s'.F ∧
      (∃ a ∈ s'.R, k < a) ∧ (∃ b ∈ s'.F, k < b) ∧
      ∃ n > k, ∃ L ≥ k, (L : ℝ) * h n < growth s'.R s'.F n := by
  obtain ⟨m,hm⟩ := t.late s.R s.F s.mem s.cop
  obtain ⟨b,hb,hnew⟩ := s.live.next (max m k)
  let F := insert b s.F
  have pos : ∀ z ∈ F, 0 < z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hh
    · omega
    · exact s.pos z hh
  let L := k + s.R.sup id + F.sup id
  have hl : k ≤ L := by unfold L; omega
  have bound : ∀ a ∈ s.R, ∀ z ∈ F, a+z ≤ L := by
    intro a ha z hz
    have hra : a ≤ s.R.sup id := Finset.le_sup (f := id) ha
    have hfb : z ≤ F.sup id := Finset.le_sup (f := id) hz
    unfold L
    omega
  have hbf : b ∈ F := Finset.mem_insert_self _ _
  obtain ⟨n,hn,U,⟨a,ha⟩,hr,hc,hu⟩ := t.blocks F ⟨b,hbf⟩ hnew.positive L
  have hcop := insertRows pos (hm b (by omega) hnew.positive) bound
    (U := U) (fun u hv => ⟨(hu _ hv).1,fun v hw => ((hu _ hv).2 v hw).1⟩)
  have hmem : (↑(s.R ∪ U) : Set ℕ) ⊆ t.rows := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h' => s.mem h') (fun h' => hr h')
  have hsub : (↑U : Set ℕ) ⊆ (↑(s.R ∪ U) : Set ℕ) :=
    fun _ hz => Finset.mem_union_right _ hz
  refine ⟨⟨s.R ∪ U,F,hmem,hnew,hcop,pos⟩,Finset.subset_union_left,
    Finset.subset_insert _ _,⟨a,hsub ha,hl.trans_lt (hu a ha).1⟩,⟨b,hbf,by omega⟩,
    n,hl.trans_lt hn,L,hl,?_⟩
  apply hc.trans_le
  unfold growth
  exact_mod_cast count_rows U hsub (B := ↑F) hbf (pos b hbf)
    (fun u hv => ((hu u hv).2 b hbf).2)


theorem count_mono {A B C D : Set ℕ} (ha : A ⊆ C) (hb : B ⊆ D) (n : ℕ) :
    growth A B n ≤ growth C D n := by
  unfold growth sumsetCounting
  exact Nat.cast_le.mpr (Set.ncard_le_ncard
    (fun _ hx => ⟨Set.add_subset_add ha hb hx.1,hx.2⟩)
    ((Set.finite_Icc 1 n).inter_of_right _))

include t in
theorem escape (hh : ∀ᶠ n in atTop, 0 < h n) :
    ∃ A B : Set ℕ, Valid A B ∧ ¬ (growth A B =O[atTop] h) := by
  choose next hn using t.step
  let s : ℕ → t.State := Nat.rec t.start (fun k x => next x k)
  have h₁ (i : ℕ) : (s i).R ⊆ (s (i+1)).R := (hn (s i) i).1
  have h₂ (i : ℕ) : (s i).F ⊆ (s (i+1)).F := (hn (s i) i).2.1
  have hm : Monotone fun i => (s i).R := monotone_nat_of_le_succ h₁
  have hf : Monotone fun i => (s i).F := monotone_nat_of_le_succ h₂
  let A := {x | ∃ i, x ∈ (s i).R}
  let B := {x | ∃ i, x ∈ (s i).F}
  have sub (i : ℕ) : (↑(s i).R : Set ℕ) ⊆ A := fun _ ha => ⟨i,ha⟩
  have sub' (i : ℕ) : (↑(s i).F : Set ℕ) ⊆ B := fun _ hb => ⟨i,hb⟩
  refine ⟨A,B,⟨Set.infinite_of_forall_exists_gt ?_,Set.infinite_of_forall_exists_gt ?_,?_⟩,?_⟩
  · intro k
    obtain ⟨x,hx,hl⟩ := (hn (s k) k).2.2.1
    exact ⟨x,sub (k+1) hx,hl⟩
  · intro k
    obtain ⟨x,hx,hl⟩ := (hn (s k) k).2.2.2.1
    exact ⟨x,sub' (k+1) hx,hl⟩
  · intro x hx y hy hne
    obtain ⟨a,⟨i,hi⟩,b,⟨j,hj⟩,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨c,⟨k,hk⟩,d,⟨l,hl⟩,rfl⟩ := Set.mem_add.mp hy
    let m := i+j+k+l
    apply (s m).cop _ _ hne
    · exact Set.mem_add.mpr ⟨a,hm (show i ≤ m by unfold m; omega) hi,
        b,hf (show j ≤ m by unfold m; omega) hj,rfl⟩
    · exact Set.mem_add.mpr ⟨c,hm (show k ≤ m by unfold m; omega) hk,
        d,hf (show l ≤ m by unfold m; omega) hl,rfl⟩
  · intro hO
    obtain ⟨c,hc⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and hh)
    obtain ⟨k,hk⟩ := exists_nat_gt c
    let j := max k N
    obtain ⟨n,hnj,L,hL,hg⟩ := (hn (s j) j).2.2.2.2
    have hcl : c ≤ (L : ℝ) := hk.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hL))
    obtain ⟨hb,hp⟩ := hN n ((le_max_right _ _).trans hnj.le)
    have hnon : 0 ≤ growth A B n := Nat.cast_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hnon,Real.norm_eq_abs,abs_of_pos hp] at hb
    exact (not_le.mpr hg) ((count_mono (sub (j+1)) (sub' (j+1)) n).trans
      (hb.trans (mul_le_mul_of_nonneg_right hcl hp.le)))

end Table
end Erdos432
end

/-! ## 4. Comparison scales and diagonalization -/

section
namespace Erdos432
open Filter Asymptotics

def Controlled (h : ℕ → ℝ) : Prop := ∃ k : ℕ, gauge k =O[atTop] h

theorem highLog (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ Real.log n :=
  ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop r))

theorem gauges_pos : ∀ᶠ n : ℕ in atTop, ∀ k, 0 < gauge k n := by
  filter_upwards [highLog 1,eventually_ge_atTop 1] with n h hn k
  have hl : 0 < Real.log n := by linarith
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos hp (pow_pos hl _)

theorem growth_nonneg (A B : Set ℕ) (n : ℕ) : 0 ≤ growth A B n := Nat.cast_nonneg _

theorem gauge_step (k : ℕ) : gauge (k+1) =o[atTop] gauge k := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [highLog (1/c),gauges_pos] with n hn hp
  rw [Real.norm_eq_abs, abs_of_pos (hp _), Real.norm_eq_abs, abs_of_pos (hp _)]
  have hl := lt_of_lt_of_le (div_pos zero_lt_one hc) hn
  have hg : gauge (k+1) n = gauge k n / Real.log n := by
    rw [gauge,gauge,pow_succ,div_mul_eq_div_div]
  rw [hg,div_le_iff₀ hl, mul_right_comm]
  exact le_mul_of_one_le_left (hp _).le (by simpa [mul_comm] using (div_le_iff₀ hc).mp hn)

theorem norm_comp {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, f n ≤ g n) : f =O[atTop] g := by
  apply IsBigO.of_bound 1
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (hf _),one_mul,Real.norm_eq_abs,
    abs_of_nonneg ((hf _).trans hn)]
  exact hn

theorem thin_scales {h : ℕ → ℝ} (hh : ¬ Controlled h) (k M N : ℕ) :
    ∃ n > N, (M : ℝ) * h n < gauge k n := by
  by_contra! H
  apply hh
  refine ⟨k, IsBigO.of_bound M ?_⟩
  filter_upwards [gauges_pos,eventually_gt_atTop N] with n hp hn
  rw [Real.norm_eq_abs,abs_of_pos (hp _),Real.norm_eq_abs]
  exact (H n hn).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))

/-- A single positive envelope for a countable list, still smaller than
every fixed logarithmic scale. -/
theorem diagonal (f : ℕ → ℕ → ℝ)
    (hf : ∀ i n, 0 ≤ f i n)
    (ht : ∀ i k : ℕ, 1 ≤ k → ∀ᶠ n in atTop, f i n ≤ gauge k n) :
    ∃ h : ℕ → ℝ, (∀ᶠ n in atTop, 0 < h n) ∧ ¬ Controlled h ∧
      ∀ i, f i =O[atTop] h := by
  classical
  let P := fun n k : ℕ => ∀ i ≤ k, f i n ≤ gauge k n
  let m := fun n : ℕ => Nat.findGreatest (P n) n
  let h := fun n => gauge (m n) n
  have ok (k : ℕ) (hk : 1 ≤ k) : ∀ᶠ n in atTop, k ≤ m n ∧ P n (m n) := by
    have he : ∀ᶠ n in atTop, ∀ i ∈ Set.Iic k, f i n ≤ gauge k n :=
      (eventually_all_finite (Set.finite_Iic k)).mpr fun i _ => ht i k hk
    filter_upwards [he,eventually_ge_atTop k] with n hn hnk
    have hp : P n k := hn
    exact ⟨Nat.le_findGreatest hnk hp,Nat.findGreatest_spec hnk hp⟩
  have hp : ∀ᶠ n in atTop, 0 < h n := gauges_pos.mono fun _ hh => hh _
  refine ⟨h,hp,?_,?_⟩
  · rintro ⟨k,hk⟩
    have hd : h =O[atTop] gauge (k+1) := by
      apply IsBigO.of_bound 1
      filter_upwards [ok (k+1) (by omega),highLog 1,gauges_pos] with n hmn hl hg
      unfold h
      rw [Real.norm_eq_abs,abs_of_pos (hg _),one_mul,Real.norm_eq_abs,abs_of_pos (hg _)]
      have h0 : 0 < Real.log n := by linarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos h0 _)
        (pow_le_pow_right₀ hl hmn.1)
    exact (hd.trans_isLittleO (gauge_step k)).not_isBigO
      (hp.mono (fun _ hh => hh.ne')).frequently hk
  · intro i
    apply norm_comp (hf i)
    filter_upwards [ok (i+1) (by omega)] with n hn
    exact hn.2 _ (by have := hn.1; omega)

end Erdos432
end

/-! ## 5. Finite row and block estimates -/

section
namespace Erdos432
open Filter

def Groups (G : Finset Pattern) (H : Pattern) : Prop :=
  (∀ b ∈ H, ∃ u : ℕ, Odd u ∧ b = u^2) ∧
  (∀ K ∈ G, K ⊆ H ∧ ∃ i : ℕ, 1 ≤ i ∧ K.card = 2^(2^i : ℕ)) ∧
  (∀ K ∈ G, ∀ J ∈ G, K ≠ J → Disjoint K J ∧ K.card ≠ J.card) ∧
  ∀ b ∈ H, ∃ K ∈ G, b ∈ K

def RowsAt (T : Finset ℕ) (X Ht : ℕ) (H : Pattern) (f : ℕ → Pattern) : Prop :=
  ∀ a ∈ T, Ht < a ∧ 2*(Ht+T.card)+2 < a ∧ f a ⊆ H ∧
    (∀ b ∈ f a, Nat.Prime (a+b) ∧ a+b ≤ X) ∧
    ∀ p : ℕ, p.Prime → p ≤ Ht → ∀ t : ℕ, (p = 2 → Odd t) → ¬ p ∣ a + t^2

/-- Fixed finite shifts. No infinite summand sets or candidate bounds appear
in the input. The hit probability may be deduced by a second moment estimate. -/
def PatternSieve : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Finset Pattern) (H : Pattern), G.Nonempty → Groups G H →
    ∃ d : ℕ, ∀ M : ℕ, ∀ᶠ X : ℕ in atTop,
      ∃ (T : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → Pattern),
        RowsAt T X M H f ∧ (∀ a ∈ T, 0 ≤ w a) ∧ (∑ a ∈ T, w a) = 1 ∧
        (∑ a ∈ T, w a ^ 2) * gauge d X ≤ 1 ∧
        ∀ K ∈ G, δ ≤ ∑ a ∈ T, if ∃ b ∈ K, b ∈ f a then w a else 0

def BlockSieve : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Finset Pattern) (H : Pattern), G.Nonempty → Groups G H →
    ∀ X : ℕ → ℕ, (∀ i, i < X i) →
    ∃ μ : Law, (∀ K ∈ G, δ ≤ μ.mass (hits K)) ∧
    ∀ F : Pattern, F.Nonempty → 0 < μ.mass (containsAll F) →
      F ⊆ H ∧ ∀ L : ℕ, ∃ i > L, ∃ U : Finset ℕ, U.Nonempty ∧
        gauge i (X i) ≤ U.card ∧ RowsAt U (X i) L H (fun _ => F)

end Erdos432
end

/-! ## 6. Limits of probability laws on events -/

section
/-! Pointwise compactness of the finite-stage pattern laws. -/
namespace Erdos432
open Filter Topology
namespace Law

variable (μ : ℕ → Law) (U : Ultrafilter ℕ)

private theorem exists_mass_limit (S : Event) :
    ∃ x : ℝ, Tendsto (fun n => (μ n).mass S) (U : Filter ℕ) (𝓝 x) := by
  let f := fun n => (μ n).mass S
  have hs : Set.Icc (0 : ℝ) 1 ∈ U.map f := by
    apply Ultrafilter.mem_map.mpr
    apply Filter.univ_mem' (f := (U : Filter ℕ))
    intro n
    exact ⟨(μ n).empty ▸ (μ n).mono (Set.empty_subset S), (μ n).bound S⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) hs
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x, hx⟩

private noncomputable def massLimit (S : Event) : ℝ :=
  (exists_mass_limit μ U S).choose

private theorem massLimit_spec (S : Event) :
    Tendsto (fun n => (μ n).mass S) (U : Filter ℕ) (𝓝 (massLimit μ U S)) :=
  (exists_mass_limit μ U S).choose_spec

/-- One ultrafilter is used for every event, preserving finite additivity. -/
noncomputable def ulimit : Law where
  mass := massLimit μ U
  empty := tendsto_nhds_unique_of_eventuallyEq (massLimit_spec μ U ∅)
    tendsto_const_nhds (Eventually.of_forall fun n => (μ n).empty)
  mono := fun S T h => le_of_tendsto_of_tendsto
    (massLimit_spec μ U S) (massLimit_spec μ U T)
    (Eventually.of_forall fun n => (μ n).mono h)
  bound := fun S => le_of_tendsto (massLimit_spec μ U S)
    (Eventually.of_forall fun n => (μ n).bound S)
  add := fun S T => tendsto_nhds_unique_of_eventuallyEq
    ((massLimit_spec μ U (S ∪ T)).add (massLimit_spec μ U (S ∩ T)))
    ((massLimit_spec μ U S).add (massLimit_spec μ U T))
    (Eventually.of_forall fun n => (μ n).add S T)

theorem tendsto_ulimit (S : Event) :
    Tendsto (fun n => (μ n).mass S) (U : Filter ℕ) (𝓝 ((ulimit μ U).mass S)) :=
  massLimit_spec μ U S

theorem ulimit_live (hu : (U : Filter ℕ) ≤ atTop) {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ N : ℕ, ∃ K : Pattern, (∀ b ∈ K, N < b) ∧
      ∀ᶠ n in atTop, δ ≤ (μ n).mass (hits K)) :
    (ulimit μ U).live (containsAll ∅) := by
  refine ⟨δ/2, half_pos hδ, fun N => ?_⟩
  obtain ⟨K, hk, hp⟩ := hh N
  have h : δ ≤ (ulimit μ U).mass (hits K) :=
    ge_of_tendsto (tendsto_ulimit μ U _) (hp.filter_mono hu)
  have he : containsAll ∅ = Set.univ := by ext; simp [containsAll]
  refine ⟨K, hk, ?_⟩
  rw [he, Set.univ_inter]
  exact (half_lt_self hδ).trans_le h

theorem ulimit_late (hu : (U : Filter ℕ) ≤ atTop)
    (S : Event) (hs : 0 < (ulimit μ U).mass S) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ 0 < (μ n).mass S := by
  have hn := (eventually_gt_atTop N).filter_mono hu
  have hp := (tendsto_ulimit μ U S).eventually (lt_mem_nhds hs)
  exact (hn.and hp).exists

end Law

theorem exists_live_limit (μ : ℕ → Law) {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ N : ℕ, ∃ K : Pattern, (∀ b ∈ K, N < b) ∧
      ∀ᶠ n in atTop, δ ≤ (μ n).mass (hits K)) :
    ∃ ν : Law, ν.live (containsAll ∅) ∧ ∀ S : Event, 0 < ν.mass S →
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ 0 < (μ n).mass S := by
  obtain ⟨U, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  exact ⟨Law.ulimit μ U, Law.ulimit_live μ U hu hδ hh, Law.ulimit_late μ U hu⟩

end Erdos432
end

/-! ## 7. From a finite estimate to blocks -/

section
/-! Pattern probabilities on a finite row set and their conversion to late blocks. -/
namespace Erdos432
open Filter Topology
open scoped Classical

/-- A probability distribution on the finitely many candidate rows at one scale. -/
structure FinLaw where
  T : Finset ℕ
  w : ℕ → ℝ
  f : ℕ → Pattern
  nonneg : ∀ a ∈ T, 0 ≤ w a
  total : (∑ a ∈ T, w a) = 1

namespace FinLaw
variable (d : FinLaw)

noncomputable def cut (S : Event) : Finset ℕ := d.T.filter fun a => d.f a ∈ S

theorem mem_cut {a : ℕ} {S : Event} : a ∈ d.cut S ↔ a ∈ d.T ∧ d.f a ∈ S :=
  Finset.mem_filter

theorem cut_sub (S : Event) : d.cut S ⊆ d.T := Finset.filter_subset _ _

noncomputable def law : Law where
  mass S := ∑ a ∈ d.cut S, d.w a
  empty := by simp [cut]
  mono := by
    intro S V h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact d.mem_cut.mpr ⟨d.cut_sub _ ha, h (d.mem_cut.mp ha).2⟩
    · intro a ha _
      exact d.nonneg a (d.cut_sub _ ha)
  bound := by
    intro S
    exact (Finset.sum_le_sum_of_subset_of_nonneg (d.cut_sub S)
      (fun a ha _ => d.nonneg a ha)).trans d.total.le
  add := by
    intro S V
    have hu : d.cut (S ∪ V) = d.cut S ∪ d.cut V := by
      ext a
      simp [mem_cut, and_or_left]
    have hi : d.cut (S ∩ V) = d.cut S ∩ d.cut V := by
      ext a
      simp only [mem_cut, Finset.mem_inter, Set.mem_inter_iff]
      tauto
    rw [hu, hi, Finset.sum_union_inter]

theorem law_mass (S : Event) : d.law.mass S = ∑ a ∈ d.cut S, d.w a := rfl

theorem law_hits (K : Pattern) :
    d.law.mass (hits K) = ∑ a ∈ d.T, if ∃ b ∈ K, b ∈ d.f a then d.w a else 0 := by
  rw [law_mass, cut, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ => by simp [hits]

theorem positive_atom (S : Event) (h : 0 < d.law.mass S) :
    ∃ P ∈ S, 0 < d.law.mass {P} := by
  have hpos : ∃ a ∈ d.cut S, 0 < d.w a := by
    by_contra! hn
    exact (not_le_of_gt h) (Finset.sum_nonpos hn)
  obtain ⟨a, ha, hw⟩ := hpos
  refine ⟨d.f a, (d.mem_cut.mp ha).2, hw.trans_le ?_⟩
  apply Finset.single_le_sum (f := d.w)
  · exact fun b hb => d.nonneg b (d.cut_sub _ hb)
  · exact d.mem_cut.mpr ⟨d.cut_sub _ ha, rfl⟩

theorem many_rows (S : Event) {g : ℝ} (hg : 0 ≤ g)
    (hs : (∑ a ∈ d.T, d.w a ^ 2) * g ≤ 1) :
    d.law.mass S ^ 2 * g ≤ ((d.cut S).card : ℝ) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (d.cut S) (fun _ => (1 : ℝ)) d.w
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have hl : (∑ a ∈ d.cut S, d.w a ^ 2) ≤ ∑ a ∈ d.T, d.w a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (d.cut_sub S) fun _ _ _ => sq_nonneg _
  rw [law_mass]
  apply (mul_le_mul_of_nonneg_right hc hg).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    ((mul_le_mul_of_nonneg_right hl hg).trans hs)

theorem restrict {X M L : ℕ} {H F : Pattern} (hr : RowsAt d.T X M H d.f)
    (hl : L ≤ M) : RowsAt (d.cut (containsAll F)) X L H (fun _ => F) := by
  have hc := Finset.card_le_card (d.cut_sub (containsAll F))
  intro a ha
  obtain ⟨ht,hf⟩ := d.mem_cut.mp ha
  change F ⊆ d.f a at hf
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr a ht
  exact ⟨hl.trans_lt h₁, by omega, hf.trans h₃, fun b hb => h₄ b (hf hb),
    fun p hp hb => h₅ p hp (hb.trans hl)⟩

end FinLaw

theorem to_blocks (h : PatternSieve) : BlockSieve := by
  obtain ⟨δ,hδ,hh⟩ := h
  refine ⟨δ,hδ,?_⟩
  intro G H hg gh X hx
  obtain ⟨d,hd⟩ := hh G H hg gh
  have hi : ∀ m : ℕ, ∃ i > m, ∃ D : FinLaw, RowsAt D.T (X i) m H D.f ∧
      (∑ a ∈ D.T, D.w a ^ 2) * gauge d (X i) ≤ 1 ∧
      ∀ K ∈ G, δ ≤ D.law.mass (hits K) := by
    intro m
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd m)
    let i := N + m + 1
    have hni : N ≤ X i := (show N ≤ i by unfold i; omega).trans (hx i).le
    obtain ⟨T,w,f,hr,hw,ht,hs,hg'⟩ := hN _ hni
    let D : FinLaw := ⟨T,w,f,hw,ht⟩
    refine ⟨i,by unfold i; omega,D,hr,hs,?_⟩
    intro K hK
    rw [D.law_hits]
    exact hg' K hK
  choose i hi' D hd' using hi
  let μ := fun m => (D m).law
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let ν := Law.ulimit μ U
  refine ⟨ν,?_,?_⟩
  · intro K hK
    exact ge_of_tendsto (Law.tendsto_ulimit μ U (hits K))
      (Eventually.of_forall fun m => (hd' m).2.2 K hK)
  intro F _ hF
  let S := containsAll F
  let c := ν.mass S / 2
  have hc : 0 < c := half_pos hF
  have hp : ∀ᶠ m in (U : Filter ℕ), c < (D m).law.mass S :=
    (Law.tendsto_ulimit μ U S).eventually (lt_mem_nhds (half_lt_self hF))
  have hlim : Tendsto (fun m => X (i m)) atTop atTop :=
    tendsto_atTop_mono (fun m => ((hi' m).trans (hx (i m))).le) tendsto_id
  have hgauge : ∀ᶠ n in atTop, gauge (d+1) n ≤ c^2 * gauge d n := by
    have hsmall := Asymptotics.isLittleO_iff.mp (gauge_step d) (show 0 < c^2 by positivity)
    filter_upwards [gauges_pos, hsmall] with n hn ht
    simpa only [Real.norm_eq_abs, abs_of_pos (hn _)] using ht
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  constructor
  · obtain ⟨m, hm⟩ := hp.exists
    have hn : (D m).cut S |>.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [FinLaw.law_mass, he, Finset.sum_empty] at hm
      exact (lt_irrefl _) (hc.trans hm)
    obtain ⟨a,ha⟩ := hn
    exact ((D m).restrict (hd' m).1 (le_refl m) a ha).2.2.1
  intro L
  have hev : ∀ᶠ m in (U : Filter ℕ), L ≤ m ∧ d ≤ m ∧
      1 ≤ Real.log (X (i m) : ℝ) ∧ (∀ k, 0 < gauge k (X (i m))) ∧
      gauge (d+1) (X (i m)) ≤ c^2 * gauge d (X (i m)) := by
    apply Eventually.filter_mono hu
    exact (eventually_ge_atTop L).and ((eventually_ge_atTop d).and
      (hlim.eventually ((highLog 1).and (gauges_pos.and hgauge))))
  obtain ⟨m, hm, hL, hdm, hlog, hpos, hest⟩ := (hp.and hev).exists
  have hcomp : gauge (i m) (X (i m)) ≤ gauge (d+1) (X (i m)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (pow_pos (zero_lt_one.trans_le hlog) _)
      (pow_le_pow_right₀ hlog (Nat.succ_le_of_lt (hdm.trans_lt (hi' m))))
  have hcard : gauge (i m) (X (i m)) ≤ (((D m).cut S).card : ℝ) :=
    (hcomp.trans hest).trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc.le hm.le 2) (hpos d).le).trans
      ((D m).many_rows S (hpos d).le (hd' m).2.1))
  have hne : ((D m).cut S).Nonempty := Finset.card_pos.mp
    (by exact_mod_cast (hpos (i m)).trans_le hcard)
  exact ⟨i m,hL.trans_lt (hi' m),_,hne,hcard,(D m).restrict (hd' m).1 hL⟩

end Erdos432
end

/-! ## 8. The congruence construction -/

section
/-!
# Adding odd-square columns in the construction for Erdős problem 432

This is the elementary CRT step in the construction of Asaka-Astronage,
https://github.com/Asaka-Astronage/erdos-432/blob/main/PAPER_EN.md .
The allowed square residue can be zero at an odd prime. At 2 its root
must be odd. We avoid every prime up to a bound for the old entries and
the differences of rows. No coprimality among old entries is needed here.

The following lemma supplies the required simultaneous congruences.
-/

namespace Erdos432

private lemma oddColumn_crt (f : ℕ → ℕ) (N : ℕ) :
    ∃ t, N < t ∧ ∀ p : ℕ, p.Prime → p ≤ N → t ≡ f p [MOD p] := by
  have hsmall : ∀ n, ∃ x, ∀ p : ℕ, p.Prime → p ≤ n → x ≡ f p [MOD p] := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, fun _ hp h => False.elim ((not_le.mpr hp.pos) h)⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      by_cases h : (n+1).Prime
      · have hfree : ∀ m : ℕ, m < n+1 → ¬ n+1 ∣ m.factorial := by
          intro m
          induction m with
          | zero => exact fun _ => h.not_dvd_one
          | succ m hm =>
            intro hlt
            rw [Nat.factorial_succ, h.dvd_mul]
            rintro (hd|hd)
            · exact (not_le.mpr hlt) (Nat.le_of_dvd (Nat.succ_pos _) hd)
            · exact hm (by omega) hd
        have hc := h.coprime_iff_not_dvd.mpr (hfree n (by omega))
        obtain ⟨y,hy,hxy⟩ := Nat.chineseRemainder hc (f (n+1)) x
        refine ⟨y, ?_⟩
        intro p hp hle
        rcases eq_or_lt_of_le hle with he|hlt
        · subst p
          exact hy
        · have hpn : p ≤ n := by omega
          exact (hxy.of_dvd (Nat.dvd_factorial hp.pos hpn)).trans (hx p hp hpn)
      · refine ⟨x, ?_⟩
        intro p hp hle
        have : p ≠ n+1 := by rintro rfl; contradiction
        exact hx p hp (by omega)
  obtain ⟨x,hx⟩ := hsmall N
  refine ⟨x + N.factorial * (N+1), ?_, ?_⟩
  · have h := Nat.mul_le_mul_right (N+1) (Nat.factorial_pos N)
    change 1 * (N+1) ≤ _ at h
    rw [one_mul] at h
    omega
  · intro p hp hle
    have hd : p ∣ N.factorial * (N+1) :=
      dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hle) _
    simpa using (hx p hp hle).add hd.modEq_zero_nat

/-- A new odd square above both the prescribed cutoff and the old columns.
Its entries are pairwise coprime and are coprime to every old entry,
including old entries outside any selected prime pattern. -/
theorem exists_odd_square_column (R H : Finset ℕ)
    (hpos : ∀ r ∈ R, ∀ h ∈ H, 0 < r + h)
    (hfree : ∀ p : ℕ, p.Prime → ∃ t : ℕ,
      (p = 2 → Odd t) ∧ ∀ r ∈ R, ¬ p ∣ r + t ^ 2)
    (L : ℕ) :
    ∃ b : ℕ, (∃ t : ℕ, Odd t ∧ b = t ^ 2) ∧ L < b ∧
      (∀ h ∈ H, h < b) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Nat.Coprime (r + b) (s + b)) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ h ∈ H, Nat.Coprime (r + b) (s + h)) := by
  let N := L + R.sup id + H.sup id + 2
  have hrle : ∀ r ∈ R, r ≤ R.sup id := fun _ hr => Finset.le_sup (f := id) hr
  have hhle : ∀ h ∈ H, h ≤ H.sup id := fun _ hh => Finset.le_sup (f := id) hh
  have hex : ∀ p, ∃ u : ℕ, Nat.Prime p →
      (p = 2 → Odd u) ∧ ∀ r ∈ R, ¬ p ∣ r + u ^ 2 := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨u,hu⟩ := hfree p hp
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => (hp h).elim⟩
  choose f hf using hex
  obtain ⟨t,ht,hmod⟩ := oddColumn_crt f N
  have hodd : Odd t := by
    apply Nat.odd_iff.mpr
    exact Eq.trans (hmod 2 Nat.prime_two (by unfold N; omega))
      (Nat.odd_iff.mp ((hf 2 Nat.prime_two).1 rfl))
  have hsq : N < t ^ 2 := by
    rw [pow_two]
    exact ht.trans_le (Nat.le_mul_of_pos_right t (by omega))
  have havoid : ∀ p : ℕ, p.Prime → p ≤ N → ∀ r ∈ R, ¬ p ∣ r + t ^ 2 := by
    intro p hp hle r hr hd
    have hm := ((hmod p hp hle).pow 2).add_left r
    exact (hf p hp).2 r hr ((hm.dvd_iff (dvd_refl p)).mp hd)
  refine ⟨t ^ 2, ⟨t,hodd,rfl⟩, by unfold N at hsq; omega, ?_, ?_, ?_⟩
  · intro h hh
    have := hhle h hh
    unfold N at hsq
    omega
  · intro r hr s hs hne
    apply Classical.byContradiction
    intro h
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hgt : N < p := lt_of_not_ge fun hle => havoid p hp hle r hr h₁
    have hm : r ≡ s [MOD p] :=
      Nat.ModEq.add_right_cancel' (t ^ 2) (h₁.modEq_zero_nat.trans h₂.zero_modEq_nat)
    have hr' := hrle r hr
    have hs' := hrle s hs
    unfold N at hgt
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : r < p),
      Nat.mod_eq_of_lt (by omega : s < p)] at hm
    exact hne hm
  · intro r hr s hs h hh
    apply Classical.byContradiction
    intro hco
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hco
    have hle := Nat.le_of_dvd (hpos s hs h hh) h₂
    have hs' := hrle s hs
    have hh' := hhle h hh
    exact havoid p hp (by unfold N; omega) r hr h₁

open scoped Pointwise

private lemma oddColumn_insert {R D : Set ℕ} {b : ℕ}
    (hold : (R + D).Pairwise Nat.Coprime)
    (hnew : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Nat.Coprime (r + b) (s + b))
    (hmix : ∀ r ∈ R, ∀ s ∈ R, ∀ h ∈ D, Nat.Coprime (r + b) (s + h)) :
    (R + insert b D).Pairwise Nat.Coprime := by
  intro x hx y hy hne
  obtain ⟨r,hr,u,hu,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨s,hs,v,hv,rfl⟩ := Set.mem_add.mp hy
  rcases Set.mem_insert_iff.mp hu with he | hu'
  · subst u
    rcases Set.mem_insert_iff.mp hv with he | hv'
    · subst v
      exact hnew r hr s hs (fun h => hne (congrArg (· + b) h))
    · exact hmix r hr s hs v hv'
  · rcases Set.mem_insert_iff.mp hv with he | hv'
    · subst v
      exact (hmix s hs r hr u hu').symm
    · exact hold (Set.add_mem_add hr hu') (Set.add_mem_add hs hv') hne

/-- Add any prescribed number of new odd-square columns. A single choice of
columns works simultaneously for every choice of rows and old columns
on which the distinct old sums are pairwise coprime. -/
theorem exists_odd_square_columns (R H : Finset ℕ)
    (hpos : ∀ r ∈ R, 0 < r)
    (hfree : ∀ p : ℕ, p.Prime → ∃ t : ℕ,
      (p = 2 → Odd t) ∧ ∀ r ∈ R, ¬ p ∣ r + t ^ 2)
    (L t : ℕ) :
    ∃ K : Finset ℕ, K.card = t ∧
      (∀ b ∈ K, (∃ u : ℕ, Odd u ∧ b = u ^ 2) ∧ L < b ∧ ∀ h ∈ H, h < b) ∧
      ∀ R' F : Finset ℕ, R' ⊆ R → F ⊆ H →
        ((R' : Set ℕ) + (F : Set ℕ)).Pairwise Nat.Coprime →
        ((R' : Set ℕ) + (↑(F ∪ K) : Set ℕ)).Pairwise Nat.Coprime := by
  induction t with
  | zero =>
    refine ⟨∅, rfl, ?_, ?_⟩
    · simp
    · intro R' F _ _ hold
      simpa using hold
  | succ t ih =>
    obtain ⟨K,hcard,hK,hpres⟩ := ih
    have hsum : ∀ r ∈ R, ∀ h ∈ H ∪ K, 0 < r + h := by
      intro r hr h _
      exact Nat.add_pos_left (hpos r hr) _
    obtain ⟨b,hb,hL,hgt,hnew,hmix⟩ :=
      exists_odd_square_column R (H ∪ K) hsum hfree L
    have hn : b ∉ K := fun h => lt_irrefl b (hgt b (Finset.mem_union.mpr (Or.inr h)))
    refine ⟨insert b K, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_not_mem hn, hcard]
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ⟨hb,hL,fun h hh => hgt h (Finset.mem_union.mpr (Or.inl hh))⟩
      · exact hK c hc
    · intro R' F hR hF hold
      rw [Finset.union_insert, Finset.coe_insert]
      apply oddColumn_insert (hpres R' F hR hF hold)
      · exact fun r hr s hs => hnew r (hR hr) s (hR hs)
      · intro r hr s hs h hh
        apply hmix r (hR hr) s (hR hs) h
        rcases Finset.mem_union.mp hh with hh | hh
        · exact Finset.mem_union.mpr (Or.inl (hF hh))
        · exact Finset.mem_union.mpr (Or.inr hh)

end Erdos432
end

/-! ## 9. Widening the column set -/

section
/-!
# Adjoining a fresh group of odd squares

The new group is larger than the union of all old groups. Its columns
are above the prescribed scale and preserve coprimality for all retained
subsets of the old table.
-/

namespace Erdos432
open scoped Pointwise

theorem widen (G : Finset Pattern) (H R : Pattern) (hg : Groups G H)
    (hpos : ∀ r ∈ R, 0 < r)
    (hfree : ∀ p : ℕ, p.Prime → ∃ t : ℕ,
      (p = 2 → Odd t) ∧ ∀ r ∈ R, ¬ p ∣ r + t ^ 2)
    (L : ℕ) :
    ∃ K : Pattern, (∀ b ∈ K, L < b) ∧ Groups (insert K G) (H ∪ K) ∧
      ∀ R' F : Finset ℕ, R' ⊆ R → F ⊆ H →
        ((R' : Set ℕ) + (F : Set ℕ)).Pairwise Nat.Coprime →
        ((R' : Set ℕ) + (↑(F ∪ K) : Set ℕ)).Pairwise Nat.Coprime := by
  obtain ⟨K,hcard,hK,hpres⟩ :=
    exists_odd_square_columns R H hpos hfree L (2 ^ (2 ^ (H.card + 1) : ℕ))
  obtain ⟨hodd,hsub,hsep,hcover⟩ := hg
  have hlarge : H.card < K.card := by
    rw [hcard]
    exact (Nat.lt_succ_self H.card).trans
      ((Nat.lt_two_pow_self (n := H.card + 1)).trans Nat.lt_two_pow_self)
  have hfresh : ∀ J ∈ G, Disjoint K J ∧ J.card < K.card := by
    intro J hJ
    have hj := (hsub J hJ).1
    refine ⟨Finset.disjoint_left.mpr ?_, (Finset.card_le_card hj).trans_lt hlarge⟩
    intro b hb hb'
    exact lt_irrefl b ((hK b hb).2.2 b (hj hb'))
  refine ⟨K, fun b hb => (hK b hb).2.1, ?_, hpres⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with hh | hk
    · exact hodd b hh
    · exact (hK b hk).1
  · intro J hJ
    rcases Finset.mem_insert.mp hJ with rfl | hj
    · exact ⟨Finset.subset_union_right, H.card + 1, Nat.succ_pos _, hcard⟩
    · exact ⟨(hsub J hj).1.trans Finset.subset_union_left, (hsub J hj).2⟩
  · intro I hI J hJ hne
    rcases Finset.mem_insert.mp hI with hi | hi
    · subst I
      rcases Finset.mem_insert.mp hJ with hj | hj
      · exact (hne hj.symm).elim
      · exact ⟨(hfresh J hj).1, (hfresh J hj).2.ne'⟩
    · rcases Finset.mem_insert.mp hJ with hj | hj
      · subst J
        exact ⟨(hfresh I hi).1.symm, (hfresh I hi).2.ne⟩
      · exact hsep I hi J hj hne
  · intro b hb
    rcases Finset.mem_union.mp hb with hh | hk
    · obtain ⟨J,hJ,hbJ⟩ := hcover b hh
      exact ⟨J, Finset.mem_insert_of_mem hJ, hbJ⟩
    · exact ⟨K, Finset.mem_insert_self _ _, hk⟩

end Erdos432
end

/-! ## 10. Keeping square witnesses in reserve -/

section
/-!
Preserving a missing square class at every prime when adding candidate rows.
The witness may depend on the prime. At 2 the witness is required to be odd.
-/

namespace Erdos432
open Finset

def FreeRows (R : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ t : ℕ, (p = 2 → Odd t) ∧ ∀ r ∈ R, ¬ p ∣ r + t ^ 2

/-- The squares of 0 through the size of S are all distinct modulo p
when twice the size is less than p. At most one is ruled out per row. -/
theorem missing_square (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (hc : 2*S.card < p) :
    ∃ t : ℕ, ∀ a ∈ S, ¬ p ∣ a + t^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := fun t : ℕ => (t : ZMod p)^2
  let g := fun a : ℕ => - (a : ZMod p)
  have hinj : Set.InjOn f (range (S.card + 1) : Set ℕ) := by
    intro x hx y hy he
    have hx' : x < S.card + 1 := mem_range.mp hx
    have hy' : y < S.card + 1 := mem_range.mp hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with heq|heq
    · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).eq_of_lt_of_lt (by omega) (by omega)
    · have hd : p ∣ x+y := by
        rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add]
        exact eq_neg_iff_add_eq_zero.mp heq
      have hz := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  have hlt : (S.image g).card < ((range (S.card + 1)).image f).card := by
    rw [card_image_of_injOn hinj, card_range]
    exact Nat.lt_succ_of_le card_image_le
  obtain ⟨_,ht,hn⟩ := exists_mem_not_mem_of_card_lt_card hlt
  obtain ⟨t,_,rfl⟩ := mem_image.mp ht
  refine ⟨t, ?_⟩
  intro a ha hd
  apply hn
  refine mem_image.mpr ⟨a,ha,?_⟩
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_pow, add_comm] at hz
  exact (eq_neg_iff_add_eq_zero.mpr hz).symm

/-- For small primes keep the old witnesses. For intermediate primes use
the new block's prime shift. A counting argument supplies a square for every large prime. -/
theorem free_add (R U : Finset ℕ) (b L : ℕ) (h : FreeRows R)
    (hb : ∃ u : ℕ, Odd u ∧ b = u ^ 2)
    (hr : ∀ a ∈ R, 0 < a+b ∧ a+b ≤ L)
    (hp : ∀ a ∈ U, L < a ∧ Nat.Prime (a+b))
    (hs : ∀ a ∈ U, ∀ p : ℕ, p.Prime → p ≤ L →
      ∀ t : ℕ, (p = 2 → Odd t) → ¬ p ∣ a + t^2)
    (hbig : ∀ a ∈ U, 2*(R.card+U.card)+2 < a) : FreeRows (R ∪ U) := by
  intro p hprime
  by_cases hsmall : p ≤ L
  · obtain ⟨t,ht,hfree⟩ := h p hprime
    refine ⟨t,ht,?_⟩
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact hfree a ha
    · exact hs a ha p hprime hsmall t ht
  by_cases hmid : p ≤ 2*(R.card+U.card)+2
  · obtain ⟨u,hu,rfl⟩ := hb
    refine ⟨u,fun _ => hu,?_⟩
    intro a ha hd
    rcases mem_union.mp ha with ha|ha
    · exact hsmall ((Nat.le_of_dvd (hr a ha).1 hd).trans (hr a ha).2)
    · have heq := ((Nat.dvd_prime (hp a ha).2).mp hd).resolve_left hprime.ne_one
      have := hbig a ha
      omega
  have hc := card_union_le R U
  obtain ⟨t,ht⟩ := missing_square (R ∪ U) hprime (by omega)
  exact ⟨t,fun he => False.elim (by omega),ht⟩

end Erdos432
end

/-! ## 11. Preparing rows for all finite choices -/

section
namespace Erdos432
open Filter
open scoped Pointwise

namespace Plan

structure State where
  G : Finset Pattern
  H : Pattern
  R : Pattern
  groups : Groups G H
  safe : FreeRows R
  pos : ∀ r ∈ R, 0 < r

def origin : State where
  G := ∅
  H := ∅
  R := ∅
  groups := by simp [Groups]
  safe := fun _ _ => ⟨1,fun _ => odd_one,by simp⟩
  pos := by simp

def Available (X : ℕ → ℕ) (H F : Pattern) : Prop :=
  F ⊆ H ∧ ∀ L : ℕ, ∃ i > L, ∃ U : Finset ℕ, U.Nonempty ∧
    gauge i (X i) ≤ U.card ∧ RowsAt U (X i) L H (fun _ => F)

def Reserved (X : ℕ → ℕ) (j : ℕ) (R F : Pattern) : Prop :=
  ∃ i > j, ∃ U : Pattern, U.Nonempty ∧ U ⊆ R ∧ gauge i (X i) ≤ U.card ∧
    ∀ a ∈ U, j < a ∧ ∀ b ∈ F, Nat.Prime (a+b) ∧ a+b ≤ X i

/-- Make a separate reservation for each viable cylinder. The witnesses
for previously reserved patterns survive subsequent additions. -/
theorem batch (X : ℕ → ℕ) (j : ℕ) (H R : Pattern)
    (hsq : ∀ b ∈ H, ∃ u : ℕ, Odd u ∧ b = u^2)
    (hp : ∀ r ∈ R, 0 < r) (hs : FreeRows R) (D : Finset Pattern)
    (hd : ∀ F ∈ D, F.Nonempty ∧ Available X H F) :
    ∃ R' : Pattern, R ⊆ R' ∧ FreeRows R' ∧ (∀ r ∈ R', 0 < r) ∧
      ∀ F ∈ D, Reserved X j R' F := by
  induction D using Finset.induction_on with
  | empty => exact ⟨R,Finset.Subset.refl _,hs,hp,by simp⟩
  | @insert F D _ ih =>
    obtain ⟨S,hr,hs',hp',ha⟩ := ih (fun P hP => hd P (Finset.mem_insert_of_mem hP))
    obtain ⟨⟨b,hb⟩,hF,hf⟩ := hd F (Finset.mem_insert_self _ _)
    let L := j + S.card + S.sup id + b
    obtain ⟨i,hi,U,hu,hsize,ht⟩ := hf L
    have hl : j ≤ L := by unfold L; omega
    have he : FreeRows (S ∪ U) := by
      apply free_add S U b L hs' (hsq b (hF hb))
      · intro a h
        have hsup : a ≤ S.sup id := Finset.le_sup (f := id) h
        have := hp' a h
        unfold L
        omega
      · exact fun a h => ⟨(ht a h).1,((ht a h).2.2.2.1 b hb).1⟩
      · exact fun a h => (ht a h).2.2.2.2
      · intro a h
        have := (ht a h).2.1
        unfold L at this
        omega
    refine ⟨S ∪ U,hr.trans Finset.subset_union_left,he,?_,?_⟩
    · intro a h
      exact (Finset.mem_union.mp h).elim (hp' a) (fun hu' => Nat.zero_lt_of_lt (ht a hu').1)
    · intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl|hm
      · exact ⟨i,hl.trans_lt hi,U,hu,Finset.subset_union_right,hsize,
          fun a h => ⟨hl.trans_lt (ht a h).1,(ht a h).2.2.2.1⟩⟩
      · obtain ⟨k,hk,V,hv,hsub,hh⟩ := ha J hm
        exact ⟨k,hk,V,hv,hsub.trans Finset.subset_union_left,hh⟩

def Transition (X : ℕ → ℕ) (δ : ℝ) (j : ℕ) (s t : State) (μ : Law) : Prop :=
  s.R ⊆ t.R ∧ s.G ⊆ t.G ∧ s.H ⊆ t.H ∧
  (∃ K ∈ t.G, ∀ b ∈ K, j < b) ∧
  (∀ K ∈ t.G, δ ≤ μ.mass (hits K)) ∧
  (∀ F : Pattern, F.Nonempty → 0 < μ.mass (containsAll F) →
    F ⊆ t.H ∧ Reserved X j t.R F) ∧
  ∀ R F : Pattern, R ⊆ s.R → F ⊆ s.H →
    ((R : Set ℕ) + (F : Set ℕ)).Pairwise Nat.Coprime →
    ∀ b ∈ t.H, ((R : Set ℕ) + (↑(insert b F) : Set ℕ)).Pairwise Nat.Coprime ∨ b ∈ s.H

theorem transition (X : ℕ → ℕ) (δ : ℝ)
    (hin : ∀ (G : Finset Pattern) (H : Pattern), G.Nonempty → Groups G H →
      ∃ μ : Law, (∀ K ∈ G, δ ≤ μ.mass (hits K)) ∧
      ∀ F : Pattern, F.Nonempty → 0 < μ.mass (containsAll F) → Available X H F)
    (j : ℕ) (s : State) :
    ∃ t : State, ∃ μ : Law, Transition X δ j s t μ := by
  classical
  obtain ⟨K,hK,hg,hc⟩ := widen s.G s.H s.R s.groups s.pos s.safe j
  obtain ⟨μ,hh,hμ⟩ := hin _ _ (Finset.insert_nonempty K s.G) hg
  let D := (s.H ∪ K).powerset.filter (fun F => F.Nonempty ∧ 0 < μ.mass (containsAll F))
  obtain ⟨R',hr,hs,hp,hblock⟩ := batch X j (s.H ∪ K) s.R hg.1 s.pos s.safe D
    (fun F h => ⟨(Finset.mem_filter.mp h).2.1,
      hμ F (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h).2.2⟩)
  refine ⟨⟨insert K s.G,s.H ∪ K,R',hg,hs,hp⟩,μ,hr,Finset.subset_insert _ _,
    Finset.subset_union_left,⟨K,Finset.mem_insert_self _ _,hK⟩,hh,?_,?_⟩
  · intro F hne hF
    have hf := (hμ F hne hF).1
    exact ⟨hf,hblock F (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hf,hne,hF⟩)⟩
  · intro R F hR hF hcop b hb
    rcases Finset.mem_union.mp hb with h|h
    · exact Or.inr h
    · left
      apply (hc R F hR hF hcop).mono
      apply Set.add_subset_add (Set.Subset.rfl)
      exact show insert b F ⊆ F ∪ K from
        Finset.insert_subset (Finset.mem_union_right F h) Finset.subset_union_left
end Plan
end Erdos432
end

/-! ## 12. Constructing a table -/

section
namespace Erdos432
open Filter
open scoped Pointwise

namespace Plan
theorem lift_finite (E : ℕ → Pattern) (hm : Monotone E)
    (F : Pattern) (hf : ∀ z ∈ F, ∃ n, z ∈ E n) :
    ∀ᶠ n in atTop, F ⊆ E n := by
  change ∀ᶠ n in atTop, ∀ z ∈ (↑F : Set ℕ), z ∈ E n
  apply (eventually_all_finite F.finite_toSet).mpr
  intro z hz
  obtain ⟨j,hj⟩ := hf z hz
  exact (eventually_ge_atTop j).mono fun n hn => hm hn hj

/-- The limiting law remembers no particular set of rows. Each new
positive cylinder can be realized after every earlier choice. -/
theorem realize_table (B : BlockSieve) (h : ℕ → ℝ) (hu : ¬ Controlled h) :
    Nonempty (Table h) := by
  classical
  choose X hx hsmall using fun i => thin_scales hu i i i
  obtain ⟨δ,hδ,hyp⟩ := B
  choose next law hnext using transition X δ (fun G H hn hg => hyp G H hn hg X hx)
  let s : ℕ → State := Nat.rec origin (fun j y => next j y)
  let μ := fun j => law j (s j)
  have tr (j : ℕ) : Transition X δ j (s j) (s (j+1)) (μ j) := hnext j (s j)
  have rm : Monotone fun j => (s j).R := monotone_nat_of_le_succ (fun j => (tr j).1)
  have gm : Monotone fun j => (s j).G := monotone_nat_of_le_succ (fun j => (tr j).2.1)
  have cm : Monotone fun j => (s j).H := monotone_nat_of_le_succ (fun j => (tr j).2.2.1)
  have hh : ∀ N : ℕ, ∃ K : Pattern, (∀ b ∈ K, N < b) ∧
      ∀ᶠ n in atTop, δ ≤ (μ n).mass (hits K) := by
    intro N
    obtain ⟨K,hK,hl⟩ := (tr N).2.2.2.1
    refine ⟨K,hl,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (tr n).2.2.2.2.1 K (gm (Nat.succ_le_succ hn) hK)
  obtain ⟨ν,hlive,hrec⟩ := exists_live_limit μ hδ hh
  let rows := {a | ∃ i, a ∈ (s i).R}
  refine ⟨⟨ν,rows,hlive,?_,?_⟩⟩
  · intro R F hr hc
    have hr' := lift_finite (fun j => (s j).R) rm R (fun _ hz => hr hz)
    by_cases hF : ∀ z ∈ F, ∃ j, z ∈ (s j).H
    · obtain ⟨j,hR,hF'⟩ := (hr'.and (lift_finite _ cm F hF)).exists
      refine ⟨(s j).H.sup id,?_⟩
      intro b hb hpos
      obtain ⟨m,hm,hμ⟩ := hrec _ hpos j
      have hsub := ((tr m).2.2.2.2.2.1 _ (Finset.insert_nonempty b F) hμ).1
      have hv : ∀ i : ℕ, j ≤ i → b ∈ (s i).H →
          ((↑R : Set ℕ) + (↑(insert b F) : Set ℕ)).Pairwise Nat.Coprime := by
        intro i hi
        induction i,hi using Nat.le_induction with
        | base =>
          intro h
          exact False.elim ((not_le.mpr hb) (Finset.le_sup (f := id) h))
        | succ i hi ih =>
          intro h
          have hg := (tr i).2.2.2.2.2.2 R F (hR.trans (rm hi))
            (hF'.trans (cm hi)) hc b h
          exact hg.elim id ih
      exact hv (m+1) (by omega) (hsub (Finset.mem_insert_self _ _))
    · refine ⟨0,?_⟩
      intro b _ hpos
      obtain ⟨m,_,hμ⟩ := hrec _ hpos 0
      have hs := ((tr m).2.2.2.2.2.1 _ (Finset.insert_nonempty b F) hμ).1
      exact False.elim (hF fun z hz => ⟨m+1,hs (Finset.mem_insert_of_mem hz)⟩)
  · intro F hn hp L
    obtain ⟨j,hj,hμ⟩ := hrec _ hp L
    obtain ⟨_,i,hi,U,hu,hs,hcard,ht⟩ := (tr j).2.2.2.2.2.1 F hn hμ
    have hli : L < i := hj.trans hi
    refine ⟨X i,hli.trans (hx i),U,hu,fun _ ha => ⟨j+1,hs ha⟩,?_,
      fun a ha => ⟨hj.trans (ht a ha).1,(ht a ha).2⟩⟩
    by_cases hh' : 0 ≤ h (X i)
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hli.le) hh').trans_lt
        ((hsmall i).trans_le hcard)
    · have hpos : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hu
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (le_of_not_ge hh')) hpos
end Plan
end Erdos432
end

/-! ## 13. Residue overlap and collisions -/

section
/-!
Residue classes shared by A and −B in Erdős problem 432.

All bounds here are finite. Multiple representations of one sum are allowed.
The deletion lemmas even allow the opposite set to be infinite. The last part
works with counts and clears denominators in the collision inequalities.
-/

namespace Erdos432
namespace Leak

open Finset
open scoped Pointwise

variable {A B : Set ℕ} {p : ℕ}

/-- A common residue class has at most one point on each side. -/
def ConditionC {α β γ : Type*} (E : Set α) (F : Set β) (f : α → γ) (g : β → γ) : Prop :=
  (∀ ⦃x⦄, x ∈ E → ∀ ⦃x'⦄, x' ∈ E → ∀ ⦃y⦄, y ∈ F → f x = g y → f x' = g y → x = x') ∧
  (∀ ⦃y⦄, y ∈ F → ∀ ⦃y'⦄, y' ∈ F → ∀ ⦃x⦄, x ∈ E → f x = g y → f x = g y' → y = y')

theorem ConditionC.unique {α β γ : Type*} {E : Set α} {F : Set β} {f : α → γ} {g : β → γ}
    (h : ConditionC E F f g) {t : γ} (he : t ∈ f '' E) (hf : t ∈ g '' F) :
    (∃! x, x ∈ E ∧ f x = t) ∧ (∃! y, y ∈ F ∧ g y = t) := by
  obtain ⟨x,hx,rfl⟩ := he
  obtain ⟨y,hy,e⟩ := hf
  exact ⟨⟨x, ⟨hx,rfl⟩, fun _ hz => h.1 hz.1 hx hy (hz.2.trans e.symm) e.symm⟩,
         ⟨y, ⟨hy,e⟩, fun _ hz => h.2 hz.1 hy hx hz.2.symm e.symm⟩⟩

/-- The sum value is the same even when several overlapping classes occur. -/
theorem same_sum (h : (A + B).Pairwise Nat.Coprime) (hp : p.Prime)
    {a a' b b' : ℕ} (ha : a ∈ A) (hb : b ∈ B) (ha' : a' ∈ A) (hb' : b' ∈ B)
    (e : (a : ZMod p) = - (b : ZMod p)) (e' : (a' : ZMod p) = - (b' : ZMod p)) :
    a + b = a' + b' := by
  by_contra hne
  have h₁ : p ∣ a + b := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [e])
  have h₂ : p ∣ a' + b' := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [e'])
  have hd := Nat.dvd_gcd h₁ h₂
  rw [(h (Set.add_mem_add ha hb) (Set.add_mem_add ha' hb') hne).gcd_eq_one] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

theorem conditionC (h : (A + B).Pairwise Nat.Coprime) (hp : p.Prime) :
    ConditionC A B (fun a => (a : ZMod p)) (fun b => - (b : ZMod p)) :=
  ⟨fun _ ha _ ha' _ hb e e' => Nat.add_right_cancel (same_sum h hp ha hb ha' hb e e'),
   fun _ hb _ hb' _ ha e e' => Nat.add_left_cancel (same_sum h hp ha hb ha hb' e e')⟩

/-- Elements of a finite part of A that meet any class from −B. -/
noncomputable def hits (E : Finset ℕ) (B : Set ℕ) (p : ℕ) : Finset ℕ := by
  classical
  exact E.filter (fun a => ∃ b ∈ B, (a : ZMod p) = - (b : ZMod p))

theorem mem_hits {E : Finset ℕ} {a : ℕ} :
    a ∈ hits E B p ↔ a ∈ E ∧ ∃ b ∈ B, (a : ZMod p) = - (b : ZMod p) := by
  classical
  exact mem_filter

theorem hits_card_le_classes (h : (A + B).Pairwise Nat.Coprime) (hp : p.Prime)
    {E : Finset ℕ} (he : (E : Set ℕ) ⊆ A)
    (T : Finset (ZMod p)) (ht : ∀ b ∈ B, - (b : ZMod p) ∈ T) :
    (hits E B p).card ≤ T.card := by
  apply card_le_card_of_injOn (fun a : ℕ => (a : ZMod p))
  · intro a ha
    obtain ⟨_,b,hb,e⟩ := mem_hits.mp ha
    exact e.symm ▸ ht b hb
  · intro a ha a' ha' e
    obtain ⟨ha,b,hb,ea⟩ := mem_hits.mp ha
    exact (conditionC h hp).1 (he ha) (he (mem_hits.mp ha').1) hb ea (e.symm.trans ea)

theorem hits_card_le (h : (A + B).Pairwise Nat.Coprime) (hp : p.Prime)
    {E : Finset ℕ} (he : (E : Set ℕ) ⊆ A) : (hits E B p).card ≤ p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  simpa only [card_univ, ZMod.card] using
    hits_card_le_classes h hp he univ (fun _ _ => mem_univ _)

theorem hits_card_le_shifts (h : (A + B).Pairwise Nat.Coprime) (hp : p.Prime)
    {E F : Finset ℕ} (he : (E : Set ℕ) ⊆ A) (hf : (F : Set ℕ) ⊆ B) :
    (hits E F p).card ≤ F.card := by
  have h' : (A + (F : Set ℕ)).Pairwise Nat.Coprime := by
    apply h.mono
    intro n hn
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hn
    exact Set.add_mem_add ha (hf hb)
  refine (hits_card_le_classes h' hp he (F.image (fun b : ℕ => - (b : ZMod p))) ?_).trans card_image_le
  exact fun b hb => mem_image_of_mem _ hb

/-- All primes up to Y. Erasing zero keeps the bound valid even at Y = 0. -/
def small (Y : ℕ) : Finset ℕ := ((range (Y+1)).erase 0).filter Nat.Prime

theorem mem_small {Y : ℕ} : p ∈ small Y ↔ p.Prime ∧ p ≤ Y := by
  simp only [small, mem_filter, mem_erase, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.ne_zero,h.2⟩,h.1⟩⟩

theorem small_card (Y : ℕ) : (small Y).card ≤ Y := by
  unfold small
  apply (card_filter_le _ _).trans
  rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos _)), card_range]
  exact le_rfl

noncomputable def discarded (E : Finset ℕ) (B : Set ℕ) (Y : ℕ) : Finset ℕ :=
  (small Y).biUnion (hits E B)

theorem discarded_card (h : (A + B).Pairwise Nat.Coprime)
    {E : Finset ℕ} (he : (E : Set ℕ) ⊆ A) (Y : ℕ) :
    (discarded E B Y).card ≤ Y^2 := by
  unfold discarded
  refine card_biUnion_le.trans ?_
  have hc := sum_le_card_nsmul (small Y) (fun p => (hits E B p).card) Y
    (fun _ hp => (hits_card_le h (mem_small.mp hp).1 he).trans (mem_small.mp hp).2)
  rw [smul_eq_mul] at hc
  rw [pow_two]
  exact hc.trans (Nat.mul_le_mul_right Y (small_card Y))

theorem discarded_card_shifts (h : (A + B).Pairwise Nat.Coprime)
    {E F : Finset ℕ} (he : (E : Set ℕ) ⊆ A) (hf : (F : Set ℕ) ⊆ B) (Y : ℕ) :
    (discarded E F Y).card ≤ Y * F.card := by
  unfold discarded
  refine card_biUnion_le.trans ?_
  have hc := sum_le_card_nsmul (small Y) (fun p => (hits E F p).card) F.card
    (fun _ hp => hits_card_le_shifts h (mem_small.mp hp).1 he hf)
  rw [smul_eq_mul] at hc
  exact hc.trans (Nat.mul_le_mul_right F.card (small_card Y))

theorem cleaning (h : (A + B).Pairwise Nat.Coprime)
    {E : Finset ℕ} (he : (E : Set ℕ) ⊆ A) (Y : ℕ) :
    ∃ U ⊆ E, E.card ≤ U.card + Y^2 ∧
      ∀ a ∈ U, ∀ b ∈ B, ∀ q : ℕ, q.Prime → q ≤ Y → ¬ q ∣ a+b := by
  have hs : discarded E B Y ⊆ E := by
    intro a ha
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp ha
    exact (mem_hits.mp ha).1
  refine ⟨E \ discarded E B Y, sdiff_subset, ?_, ?_⟩
  · exact (card_sdiff_add_card_eq_card hs).symm.le.trans
      (Nat.add_le_add_left (discarded_card h he Y) _)
  · intro a ha b hb q hq hle hd
    have e := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Nat.cast_add] at e
    exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨q,mem_small.mpr ⟨hq,hle⟩,
      mem_hits.mpr ⟨(mem_sdiff.mp ha).1,b,hb,eq_neg_of_add_eq_zero_left e⟩⟩)

/-- If both indexed points lie in A, at most 2p indices can hit a forbidden
class with either point. This applies, in particular, to x(i) = i and
y(i) = i+h in a translate intersection. -/
theorem pair_hits (h : (A + B).Pairwise Nat.Coprime) (hp : p.Prime)
    {ι : Type*} {I : Finset ι} {x y : ι → ℕ}
    (he : Set.MapsTo x I A) (hf : Set.MapsTo y I A)
    (hx : Set.InjOn x I) (hy : Set.InjOn y I) :
    ∃ U ⊆ I, I.card ≤ U.card + 2*p ∧
      ∀ i ∈ U, ∀ b ∈ B, ¬ p ∣ x i + b ∧ ¬ p ∣ y i + b := by
  classical
  let bad (f : ι → ℕ) := I.filter (fun i => ∃ b ∈ B, p ∣ f i + b)
  have bound (f : ι → ℕ) (hm : Set.MapsTo f I A) (hinj : Set.InjOn f I) :
      (bad f).card ≤ p := by
    have hs : ((I.image f : Finset ℕ) : Set ℕ) ⊆ A := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hm hi
    refine le_trans (card_le_card_of_injOn f ?_ ?_) (hits_card_le h hp hs)
    · intro i hi
      obtain ⟨hi,b,hb,hd⟩ := mem_filter.mp hi
      have heq := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      rw [Nat.cast_add] at heq
      exact mem_hits.mpr ⟨mem_image_of_mem _ hi,b,hb,eq_neg_of_add_eq_zero_left heq⟩
    · exact fun _ hi _ hj => hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
  have size : (bad x ∪ bad y).card ≤ 2*p := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (bound x he hx) (bound y hf hy))
  refine ⟨I \ (bad x ∪ bad y), sdiff_subset, card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left size _), ?_⟩
  intro i hi b hb
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact ⟨fun hd => hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,b,hb,hd⟩))),
    fun hd => hn (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,b,hb,hd⟩)))⟩

/-- Whenever |E| exceeds p, at least one residue avoids −B. -/
theorem exists_avoiding (h : (A + B).Pairwise Nat.Coprime) (hp : p.Prime)
    {E : Finset ℕ} (he : (E : Set ℕ) ⊆ A) (hc : p < E.card) :
    ∃ t : ZMod p, ∀ b ∈ B, t ≠ - (b : ZMod p) := by
  by_contra hn
  apply not_le_of_gt hc
  refine le_trans (card_le_card ?_) (hits_card_le h hp he)
  intro a ha
  apply mem_hits.mpr
  refine ⟨ha, ?_⟩
  by_contra heq
  exact hn ⟨(a : ZMod p),fun b hb e => heq ⟨b,hb,e⟩⟩

section Frequencies

variable {α β γ : Type*} [DecidableEq γ]

/-- Unnormalized residue counts. -/
def freq (E : Finset α) (f : α → γ) (t : γ) : ℕ := (E.filter fun x => f x = t).card

theorem sum_freq [Fintype γ] (E : Finset α) (f : α → γ) :
    ∑ t, freq E f t = E.card := by
  unfold freq
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _)]

theorem ConditionC.freq_le {E : Finset α} {F : Finset β} {f : α → γ} {g : β → γ}
    (h : ConditionC E F f g) (t : γ) :
    freq E f t * freq F g t ≤ freq E f t ∧ freq E f t * freq F g t ≤ freq F g t := by
  by_cases hx : freq E f t = 0
  · simp [hx]
  by_cases hy : freq F g t = 0
  · simp [hy]
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hx)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hy)
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have hf : freq E f t ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨hu,eu⟩ := mem_filter.mp hu
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    exact h.1 hu hv hy (eu.trans ey.symm) (ev.trans ey.symm)
  have hg : freq F g t ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨hu,eu⟩ := mem_filter.mp hu
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    exact h.2 hu hv hx (ex.trans eu.symm) (ex.trans ev.symm)
  exact ⟨(Nat.mul_le_mul_left _ hg).trans_eq (mul_one _),
    (Nat.mul_le_mul_right _ hf).trans_eq (one_mul _)⟩

/-- Dividing by the product of the two nonzero sizes gives at most the reciprocal
of their maximum. -/
theorem ConditionC.overlap [Fintype γ] {E : Finset α} {F : Finset β}
    {f : α → γ} {g : β → γ} (h : ConditionC E F f g) :
    ∑ t, freq E f t * freq F g t ≤ min E.card F.card :=
  le_min ((sum_le_sum fun t _ => (h.freq_le t).1).trans_eq (sum_freq E f))
         ((sum_le_sum fun t _ => (h.freq_le t).2).trans_eq (sum_freq F g))

def collisions [Fintype γ] (E : Finset α) (f : α → γ) : ℕ := ∑ t, (freq E f t)^2

theorem collisions_equiv [Fintype γ] (E : Finset α) (f : α → γ) (e : γ ≃ γ) :
    collisions E (fun a => e (f a)) = collisions E f := by
  unfold collisions
  rw [← e.sum_comp (fun t => (freq E (fun a => e (f a)) t)^2)]
  simp [freq]

theorem collisions_lower [Fintype γ] (E : Finset α) (f : α → γ) :
    E.card^2 ≤ Fintype.card γ * collisions E f := by
  simpa [sum_freq, collisions] using sum_mul_sq_le_sq_mul_sq univ
    (fun _ : γ => (1 : ℕ)) (freq E f)

/-- Cauchy–Schwarz on the sum of the two empirical distributions.
The normalized lower bound is 4 divided by the number of classes, minus
twice the reciprocal of the larger population. -/
theorem ConditionC.collision_bound [Fintype γ] {E : Finset α} {F : Finset β}
    {f : α → γ} {g : β → γ} (h : ConditionC E F f g) :
    4 * (E.card * F.card)^2 ≤ Fintype.card γ *
      (F.card^2 * collisions E f + E.card^2 * collisions F g +
        2 * (E.card * F.card) * min E.card F.card) := by
  let u := fun t => F.card * freq E f t + E.card * freq F g t
  have hu : (∑ t, u t) = 2 * (E.card * F.card) := by
    unfold u
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_freq, sum_freq]
    ring
  have hv : 4 * (E.card * F.card)^2 ≤ Fintype.card γ * ∑ t, (u t)^2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : γ => (1 : ℕ)) u
    simpa only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one,
      hu, mul_pow, show (2 : ℕ)^2 = 4 by rfl] using hcs
  refine hv.trans (Nat.mul_le_mul_left _ ?_)
  calc
    _ = F.card^2 * collisions E f + E.card^2 * collisions F g +
        2 * (E.card * F.card) * (∑ t, freq E f t * freq F g t) := by
      unfold collisions
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by unfold u; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h.overlap) _

end Frequencies

section Roots

variable [Fact p.Prime] {E F : Finset ℕ} {x y : ℕ → ℕ} {m v w J c : ZMod p}

/-- The integer maps x and y send the roots back to their original points
in A and B respectively. The second kernel equation uses −y. -/
theorem root_conditionC (h : (A + B).Pairwise Nat.Coprime)
    (he : Set.MapsTo x E A) (hf : Set.MapsTo y F B)
    (hx : Set.InjOn x E) (hy : Set.InjOn y F)
    (hm : m ≠ 0) (hc : v * c^2 = w)
    (hv : ∀ a ∈ E, v * (a : ZMod p)^2 = m * (x a : ZMod p) + J)
    (hw : ∀ b ∈ F, w * (b : ZMod p)^2 = m * (- (y b : ZMod p)) + J) :
    ConditionC E F (fun a : ℕ => (a : ZMod p)) (fun b : ℕ => c * (b : ZMod p)) := by
  have hres (a : ℕ) (ha : a ∈ E) (b : ℕ) (hb : b ∈ F)
      (e : (a : ZMod p) = c * (b : ZMod p)) : (x a : ZMod p) = - (y b : ZMod p) := by
    apply mul_left_cancel₀ hm
    apply add_right_cancel (b := J)
    rw [← hv a ha, ← hw b hb, e, mul_pow, ← mul_assoc, hc]
  have ho := conditionC h (Fact.out : p.Prime)
  exact ⟨fun a ha a' ha' b hb e e' => hx ha ha' (ho.1 (he ha) (he ha') (hf hb)
      (hres a ha b hb e) (hres a' ha' b hb e')),
    fun b hb b' hb' a ha e e' => hy hb hb' (ho.2 (hf hb) (hf hb') (he ha)
      (hres a ha b hb e) (hres a ha b' hb' e'))⟩

/-- Local bound for a prime at which a nonzero dilating factor exists.
The collision counts on both sides use ordinary, undilated residues. -/
theorem root_collision_bound (h : (A + B).Pairwise Nat.Coprime)
    (he : Set.MapsTo x E A) (hf : Set.MapsTo y F B)
    (hx : Set.InjOn x E) (hy : Set.InjOn y F)
    (hm : m ≠ 0) (hc : v * c^2 = w) (hc' : c ≠ 0)
    (hv : ∀ a ∈ E, v * (a : ZMod p)^2 = m * (x a : ZMod p) + J)
    (hw : ∀ b ∈ F, w * (b : ZMod p)^2 = m * (- (y b : ZMod p)) + J) :
    4 * (E.card * F.card)^2 ≤ p *
      (F.card^2 * collisions E (fun a => (a : ZMod p)) +
       E.card^2 * collisions F (fun b => (b : ZMod p)) +
       2 * (E.card * F.card) * min E.card F.card) := by
  have hh := (root_conditionC h he hf hx hy hm hc hv hw).collision_bound
  have hd : collisions F (fun b => c * (b : ZMod p)) =
      collisions F (fun b => (b : ZMod p)) :=
    collisions_equiv F (fun b => (b : ZMod p)) (Equiv.mulLeft₀ _ hc')
  rw [ZMod.card, hd] at hh
  exact hh

/-- If one population has at least two roots and the other has at least
one, a prime not dividing m cannot divide both kernels. -/
theorem kernels_not_both_zero (h : (A + B).Pairwise Nat.Coprime)
    (he : Set.MapsTo x E A) (hf : Set.MapsTo y F B)
    (hx : Set.InjOn x E) (he' : 1 < E.card) (hf' : F.Nonempty)
    (hm : m ≠ 0)
    (hv : ∀ a ∈ E, v * (a : ZMod p)^2 = m * (x a : ZMod p) + J)
    (hw : ∀ b ∈ F, w * (b : ZMod p)^2 = m * (- (y b : ZMod p)) + J) :
    ¬ (v = 0 ∧ w = 0) := by
  rintro ⟨rfl,rfl⟩
  obtain ⟨a,ha,a',ha',hne⟩ := one_lt_card.mp he'
  obtain ⟨b,hb⟩ := hf'
  have hres (i : ℕ) (hi : i ∈ E) : (x i : ZMod p) = - (y b : ZMod p) := by
    apply mul_left_cancel₀ hm
    apply add_right_cancel (b := J)
    rw [← hv i hi, ← hw b hb, zero_mul, zero_mul]
  exact hne (hx ha ha' ((conditionC h (Fact.out : p.Prime)).1
    (he ha) (he ha') (hf hb) (hres a ha) (hres a' ha')))

end Roots

end Leak
end Erdos432
end

/-! ## 14. The logarithmic collision budget -/

section
/-!
An exact finite form of the prime-weighted collision estimate (2).
The interval is specified by its diameter, so a translate of a set of
integers can be used without increasing the bound.
-/

namespace Erdos432.Leak
open Finset

/-- Ordered pairs having the same residue, including the diagonal. -/
def sameResidue (E : Finset ℕ) (p : ℕ) : ℕ :=
  ∑ x ∈ E, (E.filter (fun y => y ≡ x [MOD p])).card

theorem sameResidue_eq_collisions (E : Finset ℕ) (p : ℕ) [NeZero p] :
    sameResidue E p = collisions E (fun x : ℕ => (x : ZMod p)) := by
  let f := fun x : ℕ => (x : ZMod p)
  have h : sameResidue E p = ∑ x ∈ E, freq E f (f x) := by
    simp only [sameResidue, freq, f, ZMod.natCast_eq_natCast_iff]
  rw [h, ← sum_fiberwise E f (fun x => freq E f (f x))]
  unfold collisions
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ _x ∈ E.filter (fun x => f x = t), freq E f t :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = (freq E f t)^2 := by rw [sum_const, smul_eq_mul, pow_two]; rfl

variable {P E : Finset ℕ} {X x y : ℕ}

/-- Distinct primes seeing a collision divide the same nonzero difference. -/
theorem pair_product (hP : ∀ p ∈ P, Nat.Prime p) (hne : y ≠ x)
    (hxy : x ≤ y + X) (hyx : y ≤ x + X) :
    (∏ p ∈ P, if y ≡ x [MOD p] then p else 1) ≤ X := by
  let d := max x y - min x y
  have hd : 0 < d := by unfold d; omega
  have hle : d ≤ X := by unfold d; omega
  rw [← prod_filter]
  have hs : P.filter (fun p => y ≡ x [MOD p]) ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨hP p hp, ?_, hd.ne'⟩
    rcases le_total x y with h|h
    · rw [show d = y - x by unfold d; omega]
      exact (Nat.modEq_iff_dvd' h).mp e.symm
    · rw [show d = x - y by unfold d; omega]
      exact (Nat.modEq_iff_dvd' h).mp e
  exact (Nat.le_of_dvd hd ((prod_dvd_prod_of_subset _ _ (fun n => n) hs).trans
    (Nat.prod_primeFactors_dvd d))).trans hle

/-- The contribution of the diagonal is exactly the product of primes
for each member of E. All other factors together cost at most one X per pair. -/
theorem collision_product (hP : ∀ p ∈ P, Nat.Prime p)
    (hE : ∀ x ∈ E, ∀ y ∈ E, x ≤ y + X) :
    ∏ p ∈ P, p ^ sameResidue E p ≤ (∏ p ∈ P, p) ^ E.card * X^(E.card * (E.card-1)) := by
  let t := fun x y p : ℕ => if y ≡ x [MOD p] then p else 1
  have hx (x : ℕ) (hx : x ∈ E) :
      ∏ y ∈ E, ∏ p ∈ P, t x y p ≤ (∏ p ∈ P, p) * X^(E.card-1) := by
    rw [← mul_prod_erase E _ hx]
    have hdiag : (∏ p ∈ P, t x x p) = ∏ p ∈ P, p := by simp [t, Nat.ModEq.refl]
    rw [hdiag, ← card_erase_of_mem hx, ← prod_const]
    refine Nat.mul_le_mul_left _ (prod_le_prod (fun _ _ => Nat.zero_le _) ?_)
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact pair_product hP hne (hE x hx y hy) (hE y hy x hx)
  have heq (p : ℕ) : p ^ sameResidue E p = ∏ x ∈ E, ∏ y ∈ E, t x y p := by
    unfold sameResidue
    rw [← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro x _
    rw [← prod_const]
    exact prod_filter _ _
  calc
    _ = ∏ p ∈ P, ∏ x ∈ E, ∏ y ∈ E, t x y p := prod_congr rfl fun p _ => heq p
    _ = ∏ x ∈ E, ∏ y ∈ E, ∏ p ∈ P, t x y p := by
      rw [prod_comm]
      exact prod_congr rfl fun _ _ => prod_comm
    _ ≤ ∏ _x ∈ E, (∏ p ∈ P, p) * X^(E.card-1) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) hx
    _ = _ := by rw [prod_const, mul_pow, ← pow_mul, Nat.mul_comm (E.card-1)]

theorem collision_log (hP : ∀ p ∈ P, Nat.Prime p) (hX : 0 < X)
    (hE : ∀ x ∈ E, ∀ y ∈ E, x ≤ y + X) :
    ∑ p ∈ P, (sameResidue E p : ℝ) * Real.log p ≤
      (E.card : ℝ) * (∑ p ∈ P, Real.log p) +
      (E.card : ℝ) * ((E.card-1 : ℕ) : ℝ) * Real.log X := by
  have hp : ∀ p ∈ P, 0 < (p : ℝ) := fun p h => by exact_mod_cast (hP p h).pos
  have hprod : 0 < ∏ p ∈ P, (p : ℝ) := prod_pos hp
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hb : ∏ p ∈ P, (p : ℝ)^sameResidue E p ≤
      (∏ p ∈ P, (p : ℝ)) ^ E.card * (X : ℝ)^(E.card * (E.card-1)) := by
    have hnat : ((∏ p ∈ P, p ^ sameResidue E p : ℕ) : ℝ) ≤
        (((∏ p ∈ P, p) ^ E.card * X^(E.card * (E.card-1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (collision_product hP hE)
    simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_mul] using hnat
  have hl := Real.log_le_log (prod_pos (fun p h => pow_pos (hp p h) _)) hb
  rw [Real.log_prod _ _ (fun p h => (pow_pos (hp p h) _).ne'),
      Real.log_mul (pow_pos hprod _).ne' (pow_pos hx _).ne',
      Real.log_pow, Real.log_pow, Real.log_prod P _ (fun p h => (hp p h).ne'),
      Nat.cast_mul] at hl
  simpa only [Real.log_pow] using hl

end Erdos432.Leak
end

/-! ## 15. Passing a finite estimate to infinite pairs -/

section
/-!
Transfer from a uniform finite sieve estimate to the growth of any fixed
admissible pair. The finite estimate is an explicit analytic hypothesis.
-/

namespace Erdos432
open Filter Finset
open scoped Pointwise

/-- At each fixed power k, the threshold for X is independent of the two finite sets.
The residue classes on the right side are those of the negatives of its elements. -/
def FiniteSieve : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ᶠ X : ℕ in atTop,
    ∀ A B : Finset ℕ, (∀ a ∈ A, a ≤ X) → (∀ b ∈ B, b ≤ X) →
      2*k+8 ≤ A.card → 2*k+8 ≤ B.card →
      (∀ p : ℕ, p.Prime → Leak.ConditionC (A : Set ℕ) (B : Set ℕ)
        (fun a : ℕ => (a : ZMod p)) (fun b : ℕ => - (b : ZMod p))) →
      (A.card : ℝ) * (B.card : ℝ) ≤ gauge k X

namespace Truncation

/-- Include zero if it occurs in a summand set. -/
noncomputable def cut (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (· ∈ A)

theorem mem_cut {A : Set ℕ} {n a : ℕ} : a ∈ cut A n ↔ a ∈ A ∧ a ≤ n := by
  classical
  simp [cut, Nat.lt_succ_iff, and_comm]

theorem enough {A : Set ℕ} (ha : A.Infinite) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, j ≤ (cut A n).card := by
  obtain ⟨T,hT,hj⟩ := ha.exists_subset_card_eq j
  refine (eventually_ge_atTop (T.sup id)).mono ?_
  intro n hn
  rw [← hj]
  exact card_le_card fun a h => mem_cut.mpr
    ⟨hT h, le_trans (show a ≤ T.sup id from le_sup (f := id) h) hn⟩

/-- Bound distinct sums by the number of ordered pairs producing them.
Summands are natural numbers, so both coordinates of a pair lie below its sum. -/
theorem growth_le_product (A B : Set ℕ) (n : ℕ) :
    growth A B n ≤ ((cut A n).card : ℝ) * ((cut B n).card : ℝ) := by
  let pairs := cut A n ×ˢ cut B n
  let sums := pairs.image (fun z : ℕ × ℕ => z.1 + z.2)
  have hs : (A + B) ∩ Set.Icc 1 n ⊆ (sums : Set ℕ) := by
    rintro s ⟨hs,_,hle⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hs
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_cut.mpr ⟨ha,by omega⟩,mem_cut.mpr ⟨hb,by omega⟩⟩,rfl⟩
  unfold growth sumsetCounting
  rw [← Nat.cast_mul, Nat.cast_le]
  calc
    _ ≤ (sums : Set ℕ).ncard := Set.ncard_le_ncard hs sums.finite_toSet
    _ = sums.card := Set.ncard_coe_Finset _
    _ ≤ pairs.card := card_image_le
    _ = _ := card_product _ _

theorem residues {A B : Set ℕ} (v : Valid A B) (n p : ℕ) (hp : p.Prime) :
    Leak.ConditionC (cut A n : Set ℕ) (cut B n : Set ℕ)
      (fun a : ℕ => (a : ZMod p)) (fun b : ℕ => - (b : ZMod p)) := by
  apply Leak.conditionC _ hp
  apply v.2.2.mono
  intro s hs
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hs
  exact Set.add_mem_add (mem_cut.mp ha).1 (mem_cut.mp hb).1

end Truncation

theorem upper_transfer (H : FiniteSieve) (A B : Set ℕ) (v : Valid A B)
    (k : ℕ) (hk : 1 ≤ k) : ∀ᶠ n in atTop, growth A B n ≤ gauge k n := by
  filter_upwards [H k hk, Truncation.enough v.1 (2*k+8),
    Truncation.enough v.2.1 (2*k+8)] with n hs ha hb
  exact (Truncation.growth_le_product A B n).trans
    (hs _ _ (fun _ h => (Truncation.mem_cut.mp h).2)
      (fun _ h => (Truncation.mem_cut.mp h).2) ha hb (Truncation.residues v n))

end Erdos432
end

/-! ## 16. Universal growth bounds and nonexistence of a greatest order -/

section
namespace Erdos432
open Filter Asymptotics
open scoped Pointwise

def Upper (h : ℕ → ℝ) : Prop :=
  ∀ A B : Set ℕ, Valid A B → growth A B =O[atTop] h

def StrictUpper (h : ℕ → ℝ) : Prop :=
  ∀ A B : Set ℕ, Valid A B → growth A B =o[atTop] h

theorem all_scales (U : FiniteSieve) (A B : Set ℕ) (v : Valid A B) (k : ℕ) :
    growth A B =o[atTop] gauge k :=
  (norm_comp (growth_nonneg A B) (upper_transfer U A B v (k+1) (by omega))).trans_isLittleO
    (gauge_step k)

/-- This direction has only the lower, finite-pattern input. -/
theorem exceed (P : PatternSieve) (h : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < h n)
    (hu : ¬ Controlled h) : ∃ A B : Set ℕ, Valid A B ∧ ¬ (growth A B =O[atTop] h) := by
  obtain ⟨t⟩ := Plan.realize_table (to_blocks P) h hu
  exact t.escape hp

theorem exceed_at_arbitrary_factor (P : PatternSieve) (h : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < h n) (hu : ¬ Controlled h) :
    ∃ A B : Set ℕ, Valid A B ∧ ∀ C : ℝ, ∃ᶠ n in atTop, C*h n < growth A B n := by
  obtain ⟨A,B,v,he⟩ := exceed P h hp hu
  refine ⟨A,B,v,fun C => ?_⟩
  by_contra hno
  apply he
  apply IsBigO.of_bound C
  filter_upwards [hp,not_frequently.mp hno] with n hn hbound
  rw [Real.norm_eq_abs,abs_of_nonneg (growth_nonneg A B n),
    Real.norm_eq_abs,abs_of_pos hn]
  exact le_of_not_gt hbound

/-- The two analytic inputs are explicit premises, not new axioms. -/
theorem universal_envelopes (U : FiniteSieve) (P : PatternSieve)
    (h : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < h n) :
    (Upper h ↔ Controlled h) ∧ (StrictUpper h ↔ Controlled h) := by
  have h₁ : Controlled h → StrictUpper h := by
    rintro ⟨k,hk⟩ A B hv
    exact (all_scales U _ _ hv k).trans_isBigO hk
  have h₂ : StrictUpper h → Upper h := fun hh A B v => (hh A B v).isBigO
  have h₃ : Upper h → Controlled h := by
    intro hh
    by_contra hno
    obtain ⟨A,B,v,hb⟩ := exceed P h hp hno
    exact hb (hh A B v)
  exact ⟨⟨h₃,h₂ ∘ h₁⟩,⟨h₃ ∘ h₂,h₁⟩⟩

/-- One fixed pair beats every member of a given countable list
by arbitrarily large factors at arbitrarily late cutoffs. -/
theorem no_countable_cofinal (U : FiniteSieve) (P : PatternSieve)
    (A B : ℕ → Set ℕ) (hv : ∀ i, Valid (A i) (B i)) :
    ∃ C D : Set ℕ, Valid C D ∧ ∀ i, ¬ (growth C D =O[atTop] growth (A i) (B i)) := by
  obtain ⟨h,hpos,hsmall,hlarge⟩ := diagonal (fun i => growth (A i) (B i))
    (fun i => growth_nonneg _ _) (fun i => upper_transfer U _ _ (hv i))
  obtain ⟨C,D,v,he⟩ := exceed P h hpos hsmall
  exact ⟨C,D,v,fun i hi => he (hi.trans (hlarge i))⟩

theorem no_greatest (U : FiniteSieve) (P : PatternSieve) :
    ¬ ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (A+B).Pairwise Nat.Coprime ∧
      ∀ C D : Set ℕ, C.Infinite → D.Infinite → (C+D).Pairwise Nat.Coprime →
        (fun n => (sumsetCounting C D n : ℝ)) =O[atTop]
          (fun n => (sumsetCounting A B n : ℝ)) := by
  rintro ⟨A,B,ha,hb,hc,hg⟩
  obtain ⟨C,D,⟨h₁,h₂,h₃⟩,hne⟩ := no_countable_cofinal U P
    (fun _ => A) (fun _ => B) (fun _ => ⟨ha,hb,hc⟩)
  exact hne 0 (hg C D h₁ h₂ h₃)

end Erdos432
end

/-! ## 17. From prime marginals to hit probability -/

section
/-! Uniform hit probability from the two fixed-stage prime marginals. -/
namespace Erdos432
open Filter

/-- The two bounds are stated with the denominators cleared. -/
def Marginals (T : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → Pattern) (K : Pattern)
    (c C : ℝ) : Prop :=
  (∀ b ∈ K, c ≤ (K.card : ℝ) * ∑ a ∈ T, if b ∈ f a then w a else 0) ∧
    ∀ b ∈ K, ∀ j ∈ K, b ≠ j →
      (K.card : ℝ)^2 * (∑ a ∈ T, if b ∈ f a ∧ j ∈ f a then w a else 0) ≤ C

theorem hit_second_moment (T : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → Pattern)
    (K : Pattern) (hne : K.Nonempty) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ∀ a ∈ T, 0 ≤ w a) (h : Marginals T w f K c C) :
    c^2 / (c+C) ≤ ∑ a ∈ T, if ∃ b ∈ K, b ∈ f a then w a else 0 := by
  let u := fun (b a : ℕ) => if b ∈ f a then (1 : ℝ) else 0
  let m := fun a => ∑ b ∈ K, u b a
  let E := ∑ a ∈ T, m a * w a
  let E₂ := ∑ a ∈ T, m a ^ 2 * w a
  let P := fun b => ∑ a ∈ T, u b a * w a
  let D := fun b j => ∑ a ∈ T, u b a * u j a * w a
  have hn : 0 < (K.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have he : E = ∑ b ∈ K, P b := by
    unfold E m P
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hl : c ≤ E := by
    rw [he]
    apply le_of_mul_le_mul_left _ hn
    rw [Finset.mul_sum]
    calc
      _ = ∑ _ ∈ K, c := by simp
      _ ≤ _ := Finset.sum_le_sum fun b hb => by simpa [P,u] using h.1 b hb
  have hd (b : ℕ) (hb : b ∈ K) (j : ℕ) (hj : j ∈ K) :
      D b j ≤ (if b = j then P b else 0) + C / (K.card : ℝ)^2 := by
    by_cases hb' : b = j
    · subst j
      rw [if_pos rfl]
      have hh : D b b = P b := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : b ∈ f a <;> simp [u,ha]
      rw [hh]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg hb', zero_add, le_div_iff₀ (sq_pos_of_pos hn), mul_comm]
      have heq : D b j = ∑ a ∈ T, if b ∈ f a ∧ j ∈ f a then w a else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h₁ : b ∈ f a <;> by_cases h₂ : j ∈ f a <;> simp [u,h₁,h₂]
      rw [heq]
      exact h.2 b hb j hj hb'
  have hu : E₂ ≤ E + C := by
    calc
      E₂ = ∑ a ∈ T, ∑ b ∈ K, ∑ j ∈ K, u b a * u j a * w a := by
        unfold E₂ m
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ b ∈ K, ∑ j ∈ K, D b j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ b ∈ K, ∑ j ∈ K, ((if b = j then P b else 0) + C / (K.card : ℝ)^2) :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum (hd b hb)
      _ = ∑ b ∈ K, (P b + (K.card : ℝ) * (C / (K.card : ℝ)^2)) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.sum_add_distrib]
        simp [hb]
      _ = E + C := by
        rw [Finset.sum_add_distrib, ← he, Finset.sum_const, nsmul_eq_mul]
        congr 1
        field_simp; ring
  have hplus := add_pos_of_pos_of_nonneg hc hC
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hplus)
  calc
    _ = (c+C)*c^2 := by field_simp; ring
    _ ≤ 2*c*(c+C)*E - c^2*E₂ := by
      have hnon : 0 ≤ 2*c*(c+C)-c^2 := by nlinarith [mul_nonneg hc.le hC]
      linarith [mul_le_mul_of_nonneg_left hl hnon,
        mul_le_mul_of_nonneg_left hu (sq_nonneg c)]
    _ ≤ _ := by
      unfold E E₂
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      split
      · have h0 := mul_nonneg (sq_nonneg (c * m a - (c+C))) (hw a ha)
        linarith
      · rename_i hn'
        have hz : m a = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          exact if_neg (fun hh => hn' ⟨b,hb,hh⟩)
        simp [hz]

/-- Arithmetic input in terms of individual and pair marginals. -/
def MarginalSieve : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (G : Finset Pattern) (H : Pattern), G.Nonempty → Groups G H →
    ∃ d : ℕ, ∀ M : ℕ, ∀ᶠ X : ℕ in atTop,
      ∃ (T : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → Pattern),
        RowsAt T X M H f ∧ (∀ a ∈ T, 0 ≤ w a) ∧ (∑ a ∈ T, w a) = 1 ∧
        (∑ a ∈ T, w a ^ 2) * gauge d X ≤ 1 ∧
        ∀ K ∈ G, Marginals T w f K c C

theorem to_patterns (h : MarginalSieve) : PatternSieve := by
  obtain ⟨c,C,hc,hC,hm⟩ := h
  refine ⟨c^2/(c+C), by positivity, ?_⟩
  intro G H hg hH
  obtain ⟨d,hd⟩ := hm G H hg hH
  refine ⟨d,fun M => ?_⟩
  filter_upwards [hd M] with X hX
  obtain ⟨T,w,f,hr,hw,ht,hs,hk⟩ := hX
  refine ⟨T,w,f,hr,hw,ht,hs,fun K hK => ?_⟩
  obtain ⟨i,_,hi⟩ := (hH.2.1 K hK).2
  have hne : K.Nonempty := Finset.card_pos.mp (by rw [hi]; positivity)
  exact hit_second_moment T w f K hne hc hC hw (hk K hK)

end Erdos432
end

/-! ## 18. Simultaneous comparison along a common sequence -/

section
/-!
A single admissible pair for a countable list, with simultaneous comparison
at a common subsequence of cutoffs. Both finite sieve estimates are premises.
-/

namespace Erdos432
open Filter Asymptotics Finset

/-- The pair is chosen before either the desired factors or the lower bounds
on the cutoffs. At step k the comparison holds for all indices through k. -/
theorem common_cutoffs (U : FiniteSieve) (P : PatternSieve)
    (A B : ℕ → Set ℕ) (hv : ∀ i, Valid (A i) (B i)) :
    ∃ C D : Set ℕ, Valid C D ∧
      ∀ r : ℕ → ℝ, (∀ k, 0 ≤ r k) → ∀ b : ℕ → ℕ,
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, b k < n k) ∧
        ∀ k, ∀ i ≤ k, r k * growth (A i) (B i) (n k) < growth C D (n k) := by
  obtain ⟨h,hpos,hsmall,hlarge⟩ := diagonal (fun i => growth (A i) (B i))
    (fun i => growth_nonneg _ _) (fun i => upper_transfer U _ _ (hv i))
  obtain ⟨C,D,v,he⟩ := exceed_at_arbitrary_factor P h hpos hsmall
  refine ⟨C,D,v,?_⟩
  intro r hr b
  choose c hc hc' using fun i => (hlarge i).exists_nonneg
  have step (k L : ℕ) : ∃ m : ℕ, L < m ∧ b k < m ∧
      ∀ i ≤ k, r k * growth (A i) (B i) m < growth C D m := by
    let K := ∑ i ∈ range (k+1), c i
    have hl : ∀ᶠ m in atTop, ∀ i ∈ Set.Iic k,
        ‖growth (A i) (B i) m‖ ≤ c i * ‖h m‖ :=
      (eventually_all_finite (Set.finite_Iic k)).mpr fun i _ => (hc' i).bound
    obtain ⟨m,hm,hmpos,hmall,hbound⟩ :=
      ((he (r k * K)).and_eventually
        (hpos.and (hl.and (eventually_gt_atTop (max L (b k)))))).exists
    refine ⟨m,(max_lt_iff.mp hbound).1,(max_lt_iff.mp hbound).2,?_⟩
    intro i hi
    have hi' := hmall i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (growth_nonneg _ _ _),
      Real.norm_eq_abs, abs_of_pos hmpos] at hi'
    have hci : c i ≤ K :=
      single_le_sum (fun j _ => hc j) (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [mul_assoc] at hm
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hi'.trans (mul_le_mul_of_nonneg_right hci hmpos.le)) (hr k)) hm
  choose nextCut hnext using step
  let n : ℕ → ℕ := Nat.rec (nextCut 0 0) (fun k m => nextCut (k+1) m)
  refine ⟨n,strictMono_nat_of_lt_succ (fun k => (hnext (k+1) (n k)).1),?_,?_⟩
  · rintro (_|k)
    · exact (hnext 0 0).2.1
    · exact (hnext (k+1) (n k)).2.1
  · rintro (_|k)
    · exact (hnext 0 0).2.2
    · exact (hnext (k+1) (n k)).2.2

theorem common_subsequence (U : FiniteSieve) (P : PatternSieve)
    (A B : ℕ → Set ℕ) (hv : ∀ i, Valid (A i) (B i)) :
    ∃ C D : Set ℕ, Valid C D ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ k : ℕ, ∀ i ≤ k, (k : ℝ) * growth (A i) (B i) (n k) < growth C D (n k) := by
  obtain ⟨C,D,v,h⟩ := common_cutoffs U P A B hv
  obtain ⟨n,hn,_,hs⟩ := h (fun k => k) (fun k => Nat.cast_nonneg _) (fun _ => 0)
  exact ⟨C,D,v,n,hn,hs⟩

end Erdos432
end

/-! ## 19. Finite bound on primes where the kernel product is a square -/

section
/-!
A finite estimate for the total logarithmic weight of split primes.
It uses the collision product over the actual diameters of the two root sets.
There is no hypothesis about the distribution of primes.
-/

namespace Erdos432.Leak
open Finset

variable {E F P S : Finset ℕ} {p X Y : ℕ}

/-- Collision probability weighted by the logarithm of the prime. -/
noncomputable def weighted (E : Finset ℕ) (p : ℕ) : ℝ :=
  ((sameResidue E p : ℝ) / (E.card : ℝ)^2) * Real.log p

theorem weighted_upper (hne : E.Nonempty) (hP : ∀ p ∈ P, Nat.Prime p)
    (hX : 0 < X) (hd : ∀ x ∈ E, ∀ y ∈ E, x ≤ y + X) :
    ∑ p ∈ P, weighted E p ≤
      Real.log X + (∑ p ∈ P, Real.log p) * (1 / (E.card : ℝ)) := by
  have he : 0 < (E.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hx : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hs : (((E.card-1 : ℕ) : ℝ)) ≤ (E.card : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le _ _)
  have hsum : (∑ p ∈ P, weighted E p) =
      (∑ p ∈ P, (sameResidue E p : ℝ) * Real.log p) / (E.card : ℝ)^2 := by
    simp only [weighted, div_mul_eq_mul_div, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum, div_le_iff₀ (pow_pos he 2)]
  refine (collision_log hP hX hd).trans ?_
  calc
    _ ≤ (E.card : ℝ) * (∑ p ∈ P, Real.log p) +
        (E.card : ℝ) * E.card * Real.log X :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs he.le) hx)
    _ = _ := by field_simp; ring

theorem weighted_lower (hne : E.Nonempty) (hp : p.Prime) :
    Real.log p / p ≤ weighted E p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have he : 0 < (E.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hb := collisions_lower E (fun x : ℕ => (x : ZMod p))
  rw [ZMod.card, ← sameResidue_eq_collisions] at hb
  have hv : 1 / (p : ℝ) ≤ (sameResidue E p : ℝ) / (E.card : ℝ)^2 := by
    rw [div_le_div_iff₀ hpr (pow_pos he _), one_mul, mul_comm]
    exact_mod_cast hb
  exact (show Real.log p / p = 1 / (p : ℝ) * Real.log p by ring).le.trans
    (mul_le_mul_of_nonneg_right hv hl)

private theorem normalize_split {a b u v t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h : 4 * (a*b)^2 ≤ t * (b^2 * u + a^2 * v + 2 * (a*b) * min a b)) :
    4 / t ≤ u / a^2 + v / b^2 + 2 / max a b := by
  calc
    _ ≤ (b^2 * u + a^2 * v + 2 * (a*b) * min a b) / (a*b)^2 := by
      rw [div_le_div_iff₀ ht (pow_pos (mul_pos ha hb) _), mul_comm _ t]
      exact h
    _ = _ := by
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        field_simp
        ring
      · rw [min_eq_right hle, max_eq_left hle]
        field_simp
        ring

theorem weighted_split (he : E.Nonempty) (hf : F.Nonempty) (hp : p.Prime)
    {c : ZMod p} (hc : c ≠ 0)
    (h : ConditionC E F (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => c * (y : ZMod p))) :
    4 * (Real.log p / p) ≤ weighted E p + weighted F p +
      2 * (Real.log p / (max E.card F.card : ℕ)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have he' : 0 < (E.card : ℝ) := by exact_mod_cast card_pos.mpr he
  have hf' : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hh := h.collision_bound
  have hd : collisions F (fun b : ℕ => c * (b : ZMod p)) =
      collisions F (fun b : ℕ => (b : ZMod p)) :=
    collisions_equiv F (fun b => (b : ZMod p)) (Equiv.mulLeft₀ _ hc)
  rw [ZMod.card, hd, ← sameResidue_eq_collisions, ← sameResidue_eq_collisions] at hh
  have hv := normalize_split (u := (sameResidue E p : ℝ)) (v := (sameResidue F p : ℝ))
    he' hf' hpr (by exact_mod_cast hh)
  have hm := mul_le_mul_of_nonneg_right hv hl
  rw [Nat.cast_max]
  unfold weighted
  convert hm using 1 <;> ring

/-- Finite split-prime budget. On every prime of S one may dilate the second
root set by a nonzero residue so that each shared class has one root on
each side. No dilation or disjointness hypothesis is needed outside S. -/
theorem split_budget (he : E.Nonempty) (hf : F.Nonempty)
    (hX : 0 < X) (hY : 0 < Y)
    (hE : ∀ x ∈ E, ∀ y ∈ E, x ≤ y + X)
    (hF : ∀ x ∈ F, ∀ y ∈ F, x ≤ y + Y)
    (hP : ∀ p ∈ P, Nat.Prime p) (hS : S ⊆ P)
    (hs : ∀ p ∈ S, ∃ c : ZMod p, c ≠ 0 ∧
      ConditionC E F (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => c * (y : ZMod p))) :
    2 * (∑ p ∈ P, Real.log p / p) + 2 * (∑ p ∈ S, Real.log p / p) ≤
      Real.log X + Real.log Y +
      (∑ p ∈ P, Real.log p) * (1 / (E.card : ℝ) + 1 / (F.card : ℝ)) +
      2 * (∑ p ∈ S, Real.log p / (max E.card F.card : ℕ)) := by
  have hlocal (p : ℕ) (hp : p ∈ P) :
      2 * (Real.log p / p) + (if p ∈ S then 2 * (Real.log p / p) else 0) ≤
      weighted E p + weighted F p +
      (if p ∈ S then 2 * (Real.log p / (max E.card F.card : ℕ)) else 0) := by
    by_cases h : p ∈ S
    · obtain ⟨c,hc,hh⟩ := hs p h
      rw [if_pos h, if_pos h]
      linarith only [weighted_split he hf (hP p hp) hc hh]
    · rw [if_neg h, if_neg h, add_zero, add_zero, two_mul]
      exact add_le_add (weighted_lower he (hP p hp)) (weighted_lower hf (hP p hp))
  have hsum := sum_le_sum hlocal
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem,
    inter_eq_right.mpr hS, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  linarith only [hsum, weighted_upper he hP hX hE, weighted_upper hf hP hY hF]

open scoped Pointwise

/-- Application to signed kernels v and w attached to the two root populations.
Each prime in S avoids m and sees the product vw as a nonzero square. -/
theorem split_budget_of_roots {A B : Set ℕ} (h : (A + B).Pairwise Nat.Coprime)
    {x y : ℕ → ℕ} (hx : Set.MapsTo x E A) (hy : Set.MapsTo y F B)
    (hxi : Set.InjOn x E) (hyi : Set.InjOn y F)
    {v w m J : ℤ}
    (hv : ∀ a ∈ E, v * (a : ℤ)^2 = m * (x a : ℤ) + J)
    (hw : ∀ b ∈ F, w * (b : ℤ)^2 = m * (- (y b : ℤ)) + J)
    (he : E.Nonempty) (hf : F.Nonempty)
    (hX : 0 < X) (hY : 0 < Y)
    (hE : ∀ a ∈ E, ∀ b ∈ E, a ≤ b + X)
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≤ b + Y)
    (hP : ∀ p ∈ P, Nat.Prime p) (hS : S ⊆ P)
    (hs : ∀ p ∈ S, (m : ZMod p) ≠ 0 ∧
      ∃ u : ZMod p, u ≠ 0 ∧ u^2 = (v : ZMod p) * (w : ZMod p)) :
    2 * (∑ p ∈ P, Real.log p / p) + 2 * (∑ p ∈ S, Real.log p / p) ≤
      Real.log X + Real.log Y +
      (∑ p ∈ P, Real.log p) * (1 / (E.card : ℝ) + 1 / (F.card : ℝ)) +
      2 * (∑ p ∈ S, Real.log p / (max E.card F.card : ℕ)) := by
  apply split_budget he hf hX hY hE hF hP hS
  intro p hp
  letI : Fact p.Prime := ⟨hP p (hS hp)⟩
  obtain ⟨hm,u,hu,huv⟩ := hs p hp
  have hvp : (v : ZMod p) ≠ 0 := by
    intro hv0
    exact (pow_ne_zero 2 hu) (huv.trans (by rw [hv0, zero_mul]))
  have hc : (v : ZMod p) * (u / (v : ZMod p))^2 = (w : ZMod p) := by
    rw [div_pow, huv]
    field_simp
    ring
  refine ⟨u / (v : ZMod p), div_ne_zero hu hvp,
    root_conditionC (J := (J : ZMod p)) h hx hy hxi hyi hm hc ?_ ?_⟩
  · intro a ha
    have eqn := congrArg (fun z : ℤ => (z : ZMod p)) (hv a ha)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_add] using eqn
  · intro b hb
    have eqn := congrArg (fun z : ℤ => (z : ZMod p)) (hw b hb)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_add, Int.cast_neg] using eqn

end Erdos432.Leak
end

/-! ## 20. Tests of the discrepancy -/

section
/-!
Testing the squared discrepancy against any bounded real function.
The reference density is 2/p on S and zero outside S.
-/

namespace Erdos432.Leak

open Finset
variable {γ : Type*} [Fintype γ] [DecidableEq γ]

theorem bias_test (E : Finset ℕ) (f : ℕ → γ) (S : Finset γ)
    (g : γ → ℝ) (p : ℕ) (hp : Fintype.card γ = p) (hg : ∀ z, |g z| ≤ 1) :
    (∑ z, ((freq E f z : ℝ) / E.card - if z ∈ S then 2/(p:ℝ) else 0) * g z)^2 ≤
      (p : ℝ) * ∑ z, ((freq E f z : ℝ) / E.card - if z ∈ S then 2/(p:ℝ) else 0)^2 := by
  have hnorm : ∑ z, (g z)^2 ≤ (p : ℝ) := by
    calc
      _ ≤ ∑ _z : γ, (1 : ℝ) := sum_le_sum fun z _ => by
        have h := pow_le_pow_left₀ (abs_nonneg (g z)) (hg z) 2
        simpa only [sq_abs, one_pow] using h
      _ = _ := by simp [hp]
  let u := fun z => (freq E f z : ℝ) / E.card - if z ∈ S then 2/(p:ℝ) else 0
  refine (sum_mul_sq_le_sq_mul_sq univ u g).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hnorm (sum_nonneg fun _ _ => sq_nonneg _)

theorem bias_one (E : Finset ℕ) (f : ℕ → γ) (S : Finset γ)
    (p : ℕ) (hp : Fintype.card γ = p) (he : E.Nonempty) (hp' : 0 < p) :
    (1 - 2 * (S.card : ℝ) / p)^2 ≤
      (p : ℝ) * ∑ z, ((freq E f z : ℝ) / E.card - if z ∈ S then 2/(p:ℝ) else 0)^2 := by
  have h := bias_test E f S (fun _ => 1) p hp (fun _ => by simp)
  have hc : (E.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr he)).ne'
  have ht : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp').ne'
  have ha : (∑ z, (freq E f z : ℝ) / E.card) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, sum_freq, mul_inv_cancel₀ hc]
  have hb : (∑ z, if z ∈ S then 2/(p:ℝ) else 0) = 2 * (S.card : ℝ) / p := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
    ring
  simpa only [mul_one, sum_sub_distrib, ha, hb] using h

end Erdos432.Leak
end

/-! ## 21. The two distributions on complementary residue sets -/

section
namespace Erdos432.Leak
open Finset

noncomputable def gapSq {γ : Type*} [DecidableEq γ] [Fintype γ]
    (E : Finset ℕ) (f : ℕ → γ) (S : Finset γ) (p : ℕ) : ℝ :=
  ∑ z, ((freq E f z : ℝ) / E.card - if z ∈ S then 2/(p:ℝ) else 0)^2

theorem gapSq_pair {γ : Type*} [DecidableEq γ] [Fintype γ]
    (E F : Finset ℕ) (f g : ℕ → γ) (S : Finset γ) (p : ℕ)
    (hc : Fintype.card γ = p) (hp : 0 < p)
    (he : E.Nonempty) (hf : F.Nonempty)
    (hs : ∀ z ∈ S, freq F g z = 0) (ht : ∀ z ∉ S, freq E f z ≤ 1) :
    gapSq E f S p + gapSq F g Sᶜ p + 4/(p:ℝ) ≤
      (collisions E f : ℝ) / E.card^2 + (collisions F g : ℝ) / F.card^2 + 4/(E.card:ℝ) := by
  have he' : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr he
  have hf' : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hf
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let a := fun z => (freq E f z : ℝ) / E.card
  let b := fun z => (freq F g z : ℝ) / F.card
  have hloc (z : γ) :
      (a z - if z ∈ S then 2/(p:ℝ) else 0)^2 +
      (b z - if z ∈ Sᶜ then 2/(p:ℝ) else 0)^2 ≤
      a z^2 + b z^2 + (2/(p:ℝ))^2 - 4/(p:ℝ) * (a z + b z) +
        4/(p:ℝ) * (1/(E.card:ℝ)) := by
    by_cases hz : z ∈ S
    · have hb : b z = 0 := by simp [b, hs z hz]
      simp only [if_pos hz,mem_compl,if_neg (not_not.mpr hz),hb,div_eq_mul_inv]
      linarith only [show 0 ≤ 4*(p:ℝ)⁻¹ * (1*(E.card:ℝ)⁻¹) by positivity]
    · have ha : a z ≤ 1/(E.card:ℝ) := div_le_div_of_nonneg_right
        (by exact_mod_cast ht z hz) he'.le
      simp only [if_neg hz,mem_compl,if_pos hz,div_eq_mul_inv]
      rw [div_eq_mul_inv] at ha
      linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*(p:ℝ)⁻¹ by positivity)]
  have len (A : Finset ℕ) (j : ℕ → γ) (ha : 0 < (A.card : ℝ)) :
      (∑ z, (freq A j z : ℝ) / A.card) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, sum_freq, mul_inv_cancel₀ ha.ne']
  have sq (A : Finset ℕ) (j : ℕ → γ) :
      (∑ z, ((freq A j z : ℝ) / A.card)^2) = (collisions A j : ℝ) / A.card^2 := by
    simp only [div_pow, div_eq_mul_inv, ← sum_mul, mul_pow, inv_pow, collisions, Nat.cast_sum, Nat.cast_pow]
  have h := sum_le_sum (s := univ) (fun z _ => hloc z)
  dsimp [a,b] at h
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib,
    sum_add_distrib, sum_const, sum_const, card_univ, hc, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_sum, sum_add_distrib, len E f he', len F g hf', sq E f, sq F g] at h
  unfold gapSq
  have hcst : (p : ℝ) * (2/(p:ℝ))^2 - 4/(p:ℝ) * (1+1) +
      p * (4/(p:ℝ) * (1/(E.card:ℝ))) = 4/(E.card:ℝ) - 4/(p:ℝ) := by
    field_simp
    ring
  linarith only [hcst,h]


noncomputable def discrepancy (E F D : Finset ℕ) (p : ℕ) : ℝ :=
  if hp : 0 < p then
    letI : NeZero p := ⟨hp.ne'⟩
    let S := (D.image fun x : ℕ => - (x : ZMod p))ᶜ
    gapSq E (fun x => (x : ZMod p)) S p +
    gapSq F (fun x => - (x : ZMod p)) Sᶜ p
  else 0

theorem discrepancy_local {E F D : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (he : E.Nonempty) (hf : F.Nonempty) (hsub : F ⊆ D)
    (h : ConditionC E D (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => - (y : ZMod p))) :
    discrepancy E F D p * Real.log p + 4 * (Real.log p / p) ≤
      weighted E p + weighted F p + (4/(E.card:ℝ)) * Real.log p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f := fun x : ℕ => (x : ZMod p)
  let g := fun x : ℕ => - (x : ZMod p)
  let S := (D.image g)ᶜ
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hs (z) (hz : z ∈ S) : freq F g z = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_not_mem
    intro y hy
    obtain ⟨hy,hz'⟩ := mem_filter.mp hy
    exact (mem_compl.mp hz) (mem_image.mpr ⟨y,hsub hy,hz'⟩)
  have ht (z) (hz : z ∉ S) : freq E f z ≤ 1 := by
    obtain ⟨y,hy,ey⟩ := mem_image.mp (not_not.mp (mt mem_compl.mpr hz))
    apply card_le_one.mpr
    intro a ha a' ha'
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨ha',ea'⟩ := mem_filter.mp ha'
    exact h.1 ha ha' hy (ea.trans ey.symm) (ea'.trans ey.symm)
  have hgap := gapSq_pair E F f g S p (ZMod.card p) hp.pos he hf hs ht
  have hneg : collisions F g = collisions F f := collisions_equiv F f (Equiv.neg _)
  have hgap' : discrepancy E F D p + 4/(p:ℝ) ≤
      (sameResidue E p : ℝ) / E.card^2 + (sameResidue F p : ℝ) / F.card^2 + 4/(E.card:ℝ) := by
    rw [discrepancy, dif_pos hp.pos, sameResidue_eq_collisions, sameResidue_eq_collisions]
    rw [hneg] at hgap
    exact hgap
  unfold weighted
  convert mul_le_mul_of_nonneg_right hgap' hl using 1 <;> ring


/-- The prime-weighted discrepancy bound for all subpopulations. The set
D defining the reference classes may be strictly larger than F. -/
theorem discrepancy_budget {E F D P : Finset ℕ} {X Y : ℕ}
    (he : E.Nonempty) (hf : F.Nonempty) (hsub : F ⊆ D)
    (hX : 0 < X) (hY : 0 < Y)
    (hE : ∀ x ∈ E, ∀ y ∈ E, x ≤ y + X)
    (hF : ∀ x ∈ F, ∀ y ∈ F, x ≤ y + Y)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ p ∈ P, ConditionC E D (fun x : ℕ => (x : ZMod p))
      (fun y : ℕ => - (y : ZMod p))) :
    (∑ p ∈ P, discrepancy E F D p * Real.log p) +
      4 * (∑ p ∈ P, Real.log p / p) ≤
      Real.log X + Real.log Y +
      (∑ p ∈ P, Real.log p) * (5 / (E.card : ℝ) + 1 / (F.card : ℝ)) := by
  have h := sum_le_sum (s := P) (fun p hp =>
    discrepancy_local (hP p hp) he hf hsub (hc p hp))
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum] at h
  refine h.trans ?_
  refine (add_le_add_right (add_le_add (weighted_upper he hP hX hE)
    (weighted_upper hf hP hY hF)) _).trans ?_
  exact le_of_eq (by ring)

end Erdos432.Leak
end

/-! ## 22. The raw weight estimate and its consequences -/

section
/-!
The arithmetic hypothesis at the scale of the sieve, and the passage to row blocks.
The only modular condition imposed on the input is avoidance of negative odd squares.
The support bound and all scale comparisons are consequences.
-/
namespace Erdos432
open Filter

/-- The one- and two-prime estimates in a single group of shifts. -/
def PrimeMarginals (N : ℕ) (w : ℕ → ℝ) (K : Pattern) (c C : ℝ) : Prop :=
  (∀ b ∈ K, c / K.card ≤
    ∑ a ∈ Finset.Icc N (2*N), if Nat.Prime (a+b) then w a else 0) ∧
  ∀ b ∈ K, ∀ j ∈ K, b ≠ j →
    (∑ a ∈ Finset.Icc N (2*N), if Nat.Prime (a+b) ∧ Nat.Prime (a+j) then w a else 0) ≤
      C / (K.card : ℝ)^2

/-- The fixed-stage estimates (L1) of Lower.md on the complete interval [N, 2N]. -/
def L1Sieve : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  ∀ (G : Finset Pattern) (H : Pattern), G.Nonempty → Groups G H →
    ∃ D : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ w : ℕ → ℝ,
        (∀ a ∈ Finset.Icc N (2*N), 0 ≤ w a) ∧
        (∑ a ∈ Finset.Icc N (2*N), w a) = 1 ∧
        (∑ a ∈ Finset.Icc N (2*N), w a ^ 2) ≤ (Real.log N)^D / (N : ℝ) ∧
        (∀ a ∈ Finset.Icc N (2*N), 0 < w a →
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.log (Real.log (Real.log N)) →
            ∀ t : ℕ, Odd t → ¬ p ∣ a + t^2) ∧
        ∀ K ∈ G, PrimeMarginals N w K c C

namespace L1Sieve

private theorem pass_to_squares {a p : ℕ} (hp : p.Prime)
    (h : ∀ t : ℕ, Odd t → ¬ p ∣ a + t^2) (t : ℕ) (ht : p = 2 → Odd t) :
    ¬ p ∣ a + t^2 := by
  by_cases h₂ : p = 2
  · exact h t (ht h₂)
  rcases Nat.even_or_odd t with he|ho
  · intro hd
    apply h (t+p) (he.add_odd (hp.odd_of_ne_two h₂))
    rw [show a + (t+p)^2 = a + t^2 + p*(2*t+p) by ring]
    exact dvd_add hd (dvd_mul_right _ _)
  · exact h t ho

private theorem support_size (N : ℕ) (T : Finset ℕ)
    (hs : ∀ a ∈ T, a ≤ 2*N)
    (hr : ∀ a ∈ T, ∀ p : ℕ, p.Prime → p ≤ 3 →
      ∀ t : ℕ, Odd t → ¬ p ∣ a + t^2) :
    T.card ≤ (2*N)/6 + 1 := by
  have he (a) (ha : a ∈ T) : a % 6 = 4 := by
    have h₂ := hr a ha 2 Nat.prime_two (by decide) 1 odd_one
    have h₃ := hr a ha 3 Nat.prime_three (by decide) 1 odd_one
    have h₄ := hr a ha 3 Nat.prime_three (by decide) 3 (by decide)
    have hg (p u : ℕ) (hd : p ∣ 6) (hn : ¬ p ∣ a+u) : ¬ p ∣ a%6+u := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod_of_dvd a hd,
        ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]
      exact hn
    have hu : ∀ r : Fin 6, (¬ 2 ∣ r.val+1) → (¬ 3 ∣ r.val+1) →
        (¬ 3 ∣ r.val+9) → r.val = 4 := by decide
    exact hu ⟨a%6,Nat.mod_lt _ (by decide)⟩ (hg 2 1 (by decide) h₂)
      (hg 3 1 (by decide) h₃) (hg 3 9 (by decide) h₄)
  have h := Finset.card_le_card_of_injOn
    (s := T) (t := Finset.range ((2*N)/6 + 1)) (fun a => a / 6)
    (by
      intro a ha
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (hs a ha)))
    (by
      intro a ha b hb hab
      have h₁ := he a ha
      have h₂ := he b hb
      change a/6 = b/6 at hab
      omega)
  simpa using h

private theorem scale_weight {N X D : ℕ} (hn : 1 < N) (hnx : N ≤ X) (hx : X ≤ 4*N)
    (hl : 4 ≤ Real.log X) {s : ℝ} (hs : s ≤ (Real.log N)^D / (N : ℝ)) :
    s * gauge (D+1) X ≤ 1 := by
  have hn' : (1 : ℝ) < N := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans hn'
  have hlog := Real.log_pos hn'
  have hlx : 0 < Real.log X := by linarith
  have hcomp : gauge (D+1) X ≤ gauge D N := by
    rw [gauge, gauge, div_le_div_iff₀ (pow_pos hlx _) (pow_pos hlog _)]
    calc
      _ ≤ (4 * (N : ℝ)) * (Real.log X)^D := by
        apply mul_le_mul (by exact_mod_cast hx)
          (pow_le_pow_left₀ hlog.le (Real.log_le_log hn₀ (Nat.cast_le.mpr hnx)) _)
          (by positivity) (by positivity)
      _ ≤ (Real.log X * N) * (Real.log X)^D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hn₀.le) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ((Real.log N)^D / (N : ℝ)) * gauge D N :=
      mul_le_mul hs hcomp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlx.le _)) (by positivity)
    _ = 1 := by unfold gauge; field_simp

private theorem cutoff (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, (m : ℝ) ≤ Real.log (Real.log (Real.log N)) := by
  filter_upwards [highLog (Real.exp (Real.exp m))] with N h
  have h₁ := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at h₁
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h₁

private theorem restrict_marginals {N : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {K H : Pattern} {c C : ℝ} (ht : T ⊆ Finset.Icc N (2*N))
    (hz : ∀ a ∈ Finset.Icc N (2*N), a ∉ T → w a = 0)
    (hk : K ⊆ H) (hne : K.Nonempty) (hp : PrimeMarginals N w K c C) :
    Marginals T w (fun a => H.filter (fun b => Nat.Prime (a+b))) K c C := by
  have hcard : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  constructor
  · intro b hb
    have hsum : (∑ a ∈ T, if Nat.Prime (a+b) then w a else 0) =
        ∑ a ∈ Finset.Icc N (2*N), if Nat.Prime (a+b) then w a else 0 :=
      Finset.sum_subset ht fun a ha h => by simp [hz a ha h]
    simp only [Finset.mem_filter, hk hb, true_and, hsum]
    rw [mul_comm]
    exact (div_le_iff₀ hcard).mp (hp.1 b hb)
  · intro b hb j hj hbj
    have hsum : (∑ a ∈ T, if Nat.Prime (a+b) ∧ Nat.Prime (a+j) then w a else 0) =
        ∑ a ∈ Finset.Icc N (2*N), if Nat.Prime (a+b) ∧ Nat.Prime (a+j) then w a else 0 :=
      Finset.sum_subset ht fun a ha h => by simp [hz a ha h]
    simp only [Finset.mem_filter, hk hb, hk hj, true_and, hsum]
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hcard)).mp (hp.2 b hb j hj hbj)

end L1Sieve

/-- The analytic estimates imply all the scale and support requirements of MarginalSieve. -/
theorem from_l1 (h : L1Sieve) : MarginalSieve := by
  obtain ⟨c,C,hc,hC,hh⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  intro G H hg gh
  obtain ⟨D, hd⟩ := hh G H hg gh
  refine ⟨D+1,fun M => ?_⟩
  have hm : Tendsto (fun X : ℕ => X / 3) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (3*m)] with X hx
    omega
  filter_upwards [hm.eventually hd, hm.eventually (L1Sieve.cutoff (max M 3)),
    hm.eventually (eventually_ge_atTop (8*M+H.sup id+20)), highLog 4] with X hX hp hn hl
  let N := X / 3
  change 8*M+H.sup id+20 ≤ N at hn
  obtain ⟨w,hw,ht,hs,hr,hp'⟩ := hX
  let T := (Finset.Icc N (2*N)).filter (fun a => 0 < w a)
  have hT : T ⊆ Finset.Icc N (2*N) := Finset.filter_subset _ _
  have hz (a : ℕ) (ha : a ∈ Finset.Icc N (2*N)) (h : a ∉ T) : w a = 0 := by
    have hh : ¬ 0 < w a := fun h' => h (Finset.mem_filter.mpr ⟨ha,h'⟩)
    exact le_antisymm (le_of_not_gt hh) (hw a ha)
  have hb (a : ℕ) (ha : a ∈ T) : N ≤ a ∧ a ≤ 2*N := Finset.mem_Icc.mp (hT ha)
  have hsafe (a : ℕ) (ha : a ∈ T) (p : ℕ) (hpr : p.Prime) (hle : p ≤ max M 3) :
      ∀ t : ℕ, Odd t → ¬ p ∣ a + t^2 :=
    hr a (hT ha) (Finset.mem_filter.mp ha).2 p hpr ((Nat.cast_le.mpr hle).trans hp)
  have hsize := L1Sieve.support_size N T (fun a ha => (hb a ha).2)
    (fun a ha p hpr hp => hsafe a ha p hpr (hp.trans (le_max_right _ _)))
  refine ⟨T,w,fun a => H.filter (fun b => Nat.Prime (a+b)),?_,
    fun a ha => hw a (hT ha),(Finset.sum_subset hT hz).trans ht,?_,?_⟩
  · intro a ha
    have hna := hb a ha
    refine ⟨by omega,by omega,Finset.filter_subset _ _,?_,?_⟩
    · intro b hbf
      obtain ⟨hbh,hpr⟩ := Finset.mem_filter.mp hbf
      have hsup : b ≤ H.sup id := Finset.le_sup (f := id) hbh
      have hx : 3*N ≤ X := by unfold N; omega
      exact ⟨hpr,by omega⟩
    · intro p hpr hpM
      exact L1Sieve.pass_to_squares hpr (hsafe a ha p hpr (hpM.trans (le_max_left _ _)))
  · have hx : X ≤ 4*N := by unfold N at *; omega
    have hn' : N ≤ X := by unfold N; omega
    apply L1Sieve.scale_weight (N := N) (by omega) hn' hx hl
    exact (Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)).trans hs
  · intro K hk
    obtain ⟨hkh,i,_,hi⟩ := gh.2.1 K hk
    have hne : K.Nonempty := Finset.card_pos.mp (by rw [hi]; positivity)
    exact L1Sieve.restrict_marginals hT hz hkh hne (hp' K hk)

end Erdos432
end

/-! ## 23. Counting rows of simultaneous primes -/

section
/-!
# Large blocks of simultaneous prime shifts in a single coprime sumset

We retain the actual row blocks in the recursion from Section 3.
Every row gives a prime in the first column, and for each fixed finite
set of columns all sufficiently late rows give primes simultaneously.
The quantitative lower bounds use the finite analytic input PatternSieve.
The first-column observation is also used in Asaka-Astronage, Section 6,
https://github.com/Asaka-Astronage/erdos-432/blob/main/PAPER_EN.md .
-/

namespace Erdos432
open Filter
open scoped Pointwise

/-- Number of rows giving a prime at most n in the specified column. -/
noncomputable def primeColumnCounting (A : Set ℕ) (b n : ℕ) : ℕ :=
  {a | a ∈ A ∧ Nat.Prime (a+b) ∧ a+b ≤ n}.ncard

/-- Number of rows through n giving primes at most n in every column of F. -/
noncomputable def primeBatchCounting (A : Set ℕ) (F : Finset ℕ) (n : ℕ) : ℕ :=
  {a | a ∈ A ∧ a ≤ n ∧ ∀ b ∈ F, Nat.Prime (a+b) ∧ a+b ≤ n}.ncard

theorem primeBatchCounting_singleton (A : Set ℕ) (b n : ℕ) :
    primeBatchCounting A {b} n = primeColumnCounting A b n := by
  unfold primeBatchCounting primeColumnCounting
  congr 1
  ext a
  simp only [Set.mem_setOf_eq, Finset.mem_singleton, forall_eq]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1, by omega, h.2⟩⟩

namespace Table
variable {h : ℕ → ℝ} (t : Table h)

private theorem primeStep (s : t.State) (k : ℕ) :
    ∃ s' : t.State, s.R ⊆ s'.R ∧ s.F ⊆ s'.F ∧
      (∃ a ∈ s'.R, k < a) ∧ (∃ b ∈ s'.F, k < b) ∧
      ∃ n > k, ∃ L ≥ k, ∃ U : Finset ℕ, s'.R = s.R ∪ U ∧
        (L : ℝ) * h n < U.card ∧
        ∀ a ∈ U, L < a ∧ ∀ b ∈ s'.F, Nat.Prime (a+b) ∧ a+b ≤ n := by
  obtain ⟨m,hm⟩ := t.late s.R s.F s.mem s.cop
  obtain ⟨b,hb,hnew⟩ := s.live.next (max m k)
  let F := insert b s.F
  have pos : ∀ z ∈ F, 0 < z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hh
    · omega
    · exact s.pos z hh
  let L := k + s.R.sup id + F.sup id
  have hl : k ≤ L := by unfold L; omega
  have bound : ∀ a ∈ s.R, ∀ z ∈ F, a+z ≤ L := by
    intro a ha z hz
    have hra : a ≤ s.R.sup id := Finset.le_sup (f := id) ha
    have hfb : z ≤ F.sup id := Finset.le_sup (f := id) hz
    unfold L
    omega
  have hbf : b ∈ F := Finset.mem_insert_self _ _
  obtain ⟨n,hn,U,⟨a,ha⟩,hr,hc,hu⟩ := t.blocks F ⟨b,hbf⟩ hnew.positive L
  have hcop := insertRows pos (hm b (by omega) hnew.positive) bound
    (U := U) (fun u hv => ⟨(hu _ hv).1,fun v hw => ((hu _ hv).2 v hw).1⟩)
  have hmem : (↑(s.R ∪ U) : Set ℕ) ⊆ t.rows := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h' => s.mem h') (fun h' => hr h')
  have hsub : (↑U : Set ℕ) ⊆ (↑(s.R ∪ U) : Set ℕ) :=
    fun _ hz => Finset.mem_union_right _ hz
  refine ⟨⟨s.R ∪ U,F,hmem,hnew,hcop,pos⟩,Finset.subset_union_left,
    Finset.subset_insert _ _,⟨a,hsub ha,hl.trans_lt (hu a ha).1⟩,⟨b,hbf,by omega⟩,
    n,hl.trans_lt hn,L,hl,U,rfl,hc,hu⟩

include t in
theorem escape_prime_rows (hh : ∀ᶠ n in atTop, 0 < h n) :
    ∃ A B : Set ℕ, ∃ b : ℕ, Valid A B ∧ b ∈ B ∧ 0 < b ∧
      (∀ a ∈ A, 0 < a ∧ Nat.Prime (a+b)) ∧
      (∀ F : Finset ℕ, (F : Set ℕ) ⊆ B →
        ∀ᶠ a in atTop, a ∈ A → ∀ z ∈ F, Nat.Prime (a+z)) ∧
      ∀ F : Finset ℕ, (F : Set ℕ) ⊆ B → ∀ C : ℝ,
        ∃ᶠ n in atTop, C * h n < (primeBatchCounting A F n : ℝ) := by
  choose next hn using t.primeStep
  let s : ℕ → t.State := Nat.rec t.start (fun k x => next x k)
  have h₁ (i : ℕ) : (s i).R ⊆ (s (i+1)).R := (hn (s i) i).1
  have h₂ (i : ℕ) : (s i).F ⊆ (s (i+1)).F := (hn (s i) i).2.1
  have hm : Monotone fun i => (s i).R := monotone_nat_of_le_succ h₁
  have hf : Monotone fun i => (s i).F := monotone_nat_of_le_succ h₂
  let A := {x | ∃ i, x ∈ (s i).R}
  let B := {x | ∃ i, x ∈ (s i).F}
  have sub (i : ℕ) : (↑(s i).R : Set ℕ) ⊆ A := fun _ ha => ⟨i,ha⟩
  have sub' (i : ℕ) : (↑(s i).F : Set ℕ) ⊆ B := fun _ hb => ⟨i,hb⟩
  obtain ⟨b,hb,hpos⟩ := (hn (s 0) 0).2.2.2.1
  refine ⟨A,B,b,⟨Set.infinite_of_forall_exists_gt ?_,Set.infinite_of_forall_exists_gt ?_,?_⟩,
    sub' 1 hb, hpos, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨x,hx,hl⟩ := (hn (s k) k).2.2.1
    exact ⟨x,sub (k+1) hx,hl⟩
  · intro k
    obtain ⟨x,hx,hl⟩ := (hn (s k) k).2.2.2.1
    exact ⟨x,sub' (k+1) hx,hl⟩
  · intro x hx y hy hne
    obtain ⟨a,⟨i,hi⟩,b,⟨j,hj⟩,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨c,⟨k,hk⟩,d,⟨l,hl⟩,rfl⟩ := Set.mem_add.mp hy
    let m := i+j+k+l
    apply (s m).cop _ _ hne
    · exact Set.mem_add.mpr ⟨a,hm (show i ≤ m by unfold m; omega) hi,
        b,hf (show j ≤ m by unfold m; omega) hj,rfl⟩
    · exact Set.mem_add.mpr ⟨c,hm (show k ≤ m by unfold m; omega) hk,
        d,hf (show l ≤ m by unfold m; omega) hl,rfl⟩
  · intro a ha
    obtain ⟨i,hi⟩ := ha
    induction i with
    | zero =>
      change a ∈ (∅ : Finset ℕ) at hi
      exact (Finset.not_mem_empty a hi).elim
    | succ i ih =>
      obtain ⟨n,_,L,_,U,he,_,hu⟩ := (hn (s i) i).2.2.2.2
      change (s (i+1)).R = (s i).R ∪ U at he
      rw [he] at hi
      rcases Finset.mem_union.mp hi with ha | ha
      · exact ih ha
      · exact ⟨Nat.zero_lt_of_lt (hu a ha).1,
          ((hu a ha).2 b (hf (show 1 ≤ i+1 by omega) hb)).1⟩
  · intro F hF
    obtain ⟨j,hj⟩ := (Plan.lift_finite _ hf F (fun _ hz => hF hz)).exists
    filter_upwards [eventually_gt_atTop ((s j).R.sup id)] with a ha
    rintro ⟨i,hi⟩ z hz
    induction i with
    | zero =>
      change a ∈ (∅ : Finset ℕ) at hi
      exact (Finset.not_mem_empty a hi).elim
    | succ i ih =>
      by_cases hji : i+1 ≤ j
      · exact False.elim ((not_le.mpr ha) (Finset.le_sup (f := id) (hm hji hi)))
      obtain ⟨n,_,L,_,U,he,_,hu⟩ := (hn (s i) i).2.2.2.2
      change (s (i+1)).R = (s i).R ∪ U at he
      rw [he] at hi
      rcases Finset.mem_union.mp hi with ha' | ha'
      · exact ih ha'
      · exact ((hu a ha').2 z (hf (le_of_not_ge hji) (hj hz))).1
  · intro F hF C
    obtain ⟨i,hi⟩ := (Plan.lift_finite _ hf F (fun _ hz => hF hz)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.mp hh
    obtain ⟨k,hk⟩ := exists_nat_gt C
    rw [frequently_atTop]
    intro M
    let j := i+N+k+M
    obtain ⟨n,hnj,L,hL,U,he,hc,hu⟩ := (hn (s j) j).2.2.2.2
    have hcl : C ≤ (L : ℝ) := hk.le.trans (Nat.cast_le.mpr (by unfold j at hL; omega))
    have hpos := hN n (by unfold j at hnj; omega)
    have hcount : U.card ≤ primeBatchCounting A F n := by
      let D := {a | a ∈ A ∧ a ≤ n ∧ ∀ z ∈ F, Nat.Prime (a+z) ∧ a+z ≤ n}
      have hD : D.Finite := (Set.finite_Iic n).subset fun _ ha => ha.2.1
      have hinc : (U : Set ℕ) ⊆ D := by
        intro a ha
        have hmem : a ∈ (s (j+1)).R := by
          change (s (j+1)).R = (s j).R ∪ U at he
          rw [he]
          exact Finset.mem_union_right _ ha
        have hbn := ((hu a ha).2 b (hf (show 1 ≤ j+1 by omega) hb)).2
        exact ⟨sub (j+1) hmem, by omega, fun z hz =>
          (hu a ha).2 z (hf (show i ≤ j+1 by unfold j; omega) (hi hz))⟩
      simpa [primeBatchCounting,D] using Set.ncard_le_ncard hinc hD
    exact ⟨n,by unfold j at hnj; omega,
      ((mul_le_mul_of_nonneg_right hcl hpos.le).trans_lt hc).trans_le
        (Nat.cast_le.mpr hcount)⟩

end Table

/-- A common pair and one fixed column suffice for unbounded factors. -/
theorem exceed_prime_column (P : PatternSieve) (h : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < h n) (hu : ¬ Controlled h) :
    ∃ A B : Set ℕ, ∃ b : ℕ, Valid A B ∧ b ∈ B ∧ 0 < b ∧
      (∀ a ∈ A, 0 < a ∧ Nat.Prime (a+b)) ∧
      ∀ C : ℝ, ∃ᶠ n in atTop, C*h n < (primeColumnCounting A b n : ℝ) := by
  obtain ⟨t⟩ := Plan.realize_table (to_blocks P) h hu
  obtain ⟨A,B,b,v,hb,hbpos,ha,_,hbig⟩ := t.escape_prime_rows hp
  refine ⟨A,B,b,v,hb,hbpos,ha,fun C => ?_⟩
  have hsub : (↑({b} : Finset ℕ) : Set ℕ) ⊆ B := by simpa
  simpa only [primeBatchCounting_singleton] using hbig {b} hsub C

/-- Every fixed finite set of columns has simultaneous prime peaks
in the very same infinite pair. -/
theorem exceed_prime_batches (P : PatternSieve) (h : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < h n) (hu : ¬ Controlled h) :
    ∃ A B : Set ℕ, Valid A B ∧
      ∀ F : Finset ℕ, (F : Set ℕ) ⊆ B →
        (∀ᶠ a in atTop, a ∈ A → ∀ b ∈ F, Nat.Prime (a+b)) ∧
        ∀ C : ℝ, ∃ᶠ n in atTop, C*h n < (primeBatchCounting A F n : ℝ) := by
  obtain ⟨t⟩ := Plan.realize_table (to_blocks P) h hu
  obtain ⟨A,B,_,v,_,_,_,hprime,hbig⟩ := t.escape_prime_rows hp
  exact ⟨A,B,v,fun F hf => ⟨hprime F hf,hbig F hf⟩⟩

end Erdos432
end

/-! ## 24. Simultaneous prime rows at common cutoffs -/

section
/-!
# Common cutoffs for simultaneous prime rows

We choose the new infinite pair once. After that choice, both the requested
finite sets of columns and the comparison factors may vary arbitrarily with
the stage. The two analytic sieve estimates remain explicit hypotheses.
-/

namespace Erdos432
open Filter Asymptotics

private theorem choose_strict_cutoffs (Q : ℕ → ℕ → Prop)
    (hq : ∀ k, ∃ᶠ n in atTop, Q k n) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k, Q k (n k) := by
  have h : ∀ k m : ℕ, ∃ n, m < n ∧ Q k n := by
    intro k m
    obtain ⟨n,hn,hqn⟩ := frequently_atTop.mp (hq k) (m+1)
    exact ⟨n,hn,hqn⟩
  choose next hn using h
  let n : ℕ → ℕ := Nat.rec (next 0 0) (fun k x => next (k+1) x)
  refine ⟨n,strictMono_nat_of_lt_succ (fun k => (hn (k+1) (n k)).1),?_⟩
  rintro (_|k)
  · exact (hn 0 0).2
  · exact (hn (k+1) (n k)).2

/-- The same stage beats all the first k+1 functions. No monotonicity
of the comparison functions, the factors or the pattern sizes is needed. -/
private theorem finite_list_peak (h g : ℕ → ℝ) (f : ℕ → ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < h n)
    (hf : ∀ i, f i =O[atTop] h)
    (hg : ∀ c : ℝ, ∃ᶠ n in atTop, c * h n < g n) (k : ℕ) (C : ℝ) :
    ∃ᶠ n in atTop, ∀ i ≤ k, C * f i n < g n := by
  choose d hd using fun i => (hf i).bound
  obtain ⟨D,hD⟩ := ((Set.finite_Iic k).image d).bddAbove
  have hb : ∀ᶠ n in atTop, ∀ i ∈ Set.Iic k, ‖f i n‖ ≤ d i * ‖h n‖ :=
    (eventually_all_finite (Set.finite_Iic k)).mpr fun i _ => hd i
  refine ((hg (‖C‖ * D)).and_eventually (hp.and hb)).mono ?_
  rintro n ⟨hle,hpos,hn⟩ i hi
  have hdi : d i ≤ D := hD ⟨i,hi,rfl⟩
  have hfi := hn i hi
  rw [Real.norm_eq_abs (h n), abs_of_pos hpos] at hfi
  calc
    C * f i n ≤ ‖C * f i n‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ = ‖C‖ * ‖f i n‖ := norm_mul _ _
    _ ≤ ‖C‖ * (D * h n) := mul_le_mul_of_nonneg_left
      (hfi.trans (mul_le_mul_of_nonneg_right hdi hpos.le)) (norm_nonneg _)
    _ = ‖C‖ * D * h n := (mul_assoc _ _ _).symm
    _ < g n := hle

/-- Given any countable list of valid pairs, choose one valid pair and
a fixed column of primes. For any sequence of finite column sets within
the new pair and any prescribed factors, a strictly increasing sequence
of cutoffs makes the simultaneous prime rows exceed every earlier pair's
whole sumset count by the requested factor. -/
theorem prime_batches_common (U : FiniteSieve) (P : PatternSieve)
    (A₀ B₀ : ℕ → Set ℕ) (hv : ∀ i, Valid (A₀ i) (B₀ i)) :
    ∃ A B : Set ℕ, ∃ b : ℕ, Valid A B ∧ b ∈ B ∧ 0 < b ∧
      (∀ a ∈ A, 0 < a ∧ Nat.Prime (a+b)) ∧
      (∀ F : Finset ℕ, (F : Set ℕ) ⊆ B →
        ∀ᶠ a in atTop, a ∈ A → ∀ z ∈ F, Nat.Prime (a+z)) ∧
      ∀ (F : ℕ → Finset ℕ) (C : ℕ → ℝ), (∀ k, (F k : Set ℕ) ⊆ B) →
        ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k, ∀ i ≤ k,
          C k * growth (A₀ i) (B₀ i) (n k) <
            (primeBatchCounting A (F k) (n k) : ℝ) := by
  obtain ⟨h,hpos,hsmall,hlarge⟩ := diagonal (fun i => growth (A₀ i) (B₀ i))
    (fun i => growth_nonneg _ _) (fun i => upper_transfer U _ _ (hv i))
  obtain ⟨t⟩ := Plan.realize_table (to_blocks P) h hsmall
  obtain ⟨A,B,b,v,hb,hbpos,ha,hprime,hbig⟩ := t.escape_prime_rows hpos
  refine ⟨A,B,b,v,hb,hbpos,ha,hprime,?_⟩
  intro F C hF
  refine choose_strict_cutoffs (fun k n => ∀ i ≤ k,
    C k * growth (A₀ i) (B₀ i) n < (primeBatchCounting A (F k) n : ℝ)) ?_
  intro k
  exact finite_list_peak h (fun n => (primeBatchCounting A (F k) n : ℝ))
    (fun i => growth (A₀ i) (B₀ i)) hpos hlarge (hbig (F k) (hF k)) k (C k)

end Erdos432
end

/-! ## 25. Theorems under the two arithmetic hypotheses -/

section
namespace Erdos432
open Filter Asymptotics
open scoped Pointwise

/-- The bound for all ordered pairs is stronger than a bound for distinct sums. -/
theorem ordered_upper (U : FiniteSieve) (A B : Set ℕ) (v : Valid A B) (k : ℕ) :
    (fun n => ((Truncation.cut A n).card : ℝ) * (Truncation.cut B n).card) =o[atTop] gauge k := by
  apply IsBigO.trans_isLittleO _ (gauge_step k)
  apply norm_comp (fun n => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  filter_upwards [U (k+1) (by omega), Truncation.enough v.1 (2*(k+1)+8),
    Truncation.enough v.2.1 (2*(k+1)+8)] with n hs ha hb
  exact hs _ _ (fun _ h => (Truncation.mem_cut.mp h).2)
    (fun _ h => (Truncation.mem_cut.mp h).2) ha hb (Truncation.residues v n)

/-- The two proposed analytic inputs are (F) in NoGreatest.md and (L1)
in Lower.md. Both are explicit hypotheses in this theorem. -/
theorem from_F_L1 (U : FiniteSieve) (L : L1Sieve) :
    (∀ A B, Valid A B → ∀ k, growth A B =o[atTop] gauge k) ∧
    (∀ h, (∀ᶠ n in atTop, 0 < h n) →
      (Upper h ↔ Controlled h) ∧ (StrictUpper h ↔ Controlled h)) ∧
    (∀ A B : ℕ → Set ℕ, (∀ i, Valid (A i) (B i)) →
      ∃ C D : Set ℕ, Valid C D ∧
        ∀ i, ¬ (growth C D =O[atTop] growth (A i) (B i))) ∧
    (¬ ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (A+B).Pairwise Nat.Coprime ∧
      ∀ C D : Set ℕ, C.Infinite → D.Infinite → (C+D).Pairwise Nat.Coprime →
        (fun n => (sumsetCounting C D n : ℝ)) =O[atTop]
          (fun n => (sumsetCounting A B n : ℝ))) := by
  have P := to_patterns (from_l1 L)
  exact ⟨all_scales U, universal_envelopes U P, no_countable_cofinal U P, no_greatest U P⟩

end Erdos432
end

/-! ## 26. Finite energy bound via popular sums -/

section
/-!
A finite additive energy estimate for the first side of a coprime sumset.
The proof uses popular sums in place of popular differences. The two collision
budgets are combined with linear inequalities, without a selection of good primes.
-/

namespace Erdos432.Leak
open Finset
open scoped Pointwise

variable {p X : ℕ} {E D P H : Finset ℕ} {R : ℝ}

private def slice (E : Finset ℕ) (h : ℕ) : Finset ℕ :=
  ((E ×ˢ E).filter fun a => a.1 + a.2 = h).image Prod.fst

private theorem slice_mem {x h : ℕ} :
    x ∈ slice E h ↔ x ∈ E ∧ ∃ y ∈ E, x+y=h := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,hab,ha⟩ := mem_image.mp hx
    obtain ⟨hab,he⟩ := mem_filter.mp hab
    obtain ⟨ha',hb⟩ := mem_product.mp hab
    change a = x at ha
    subst x
    exact ⟨ha',b,hb,he⟩
  · rintro ⟨hx,y,hy,e⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e⟩,rfl⟩

private theorem slice_card (E : Finset ℕ) (h : ℕ) :
    (slice E h).card = ((E ×ˢ E).filter fun a => a.1 + a.2 = h).card := by
  apply card_image_of_injOn
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
  have h₁ : a+b=h := (mem_filter.mp hab).2
  have h₂ : c+d=h := (mem_filter.mp hcd).2
  change a=c at e
  exact Prod.ext e (show b=d by omega)

private theorem sum_slices (E : Finset ℕ) :
    (∑ h ∈ E+E, ((slice E h).card : ℝ)) = (E.card : ℝ)^2 := by
  simp only [slice_card, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter (E ×ˢ E) (E+E) (fun a => a.1+a.2),
    filter_true_of_mem (fun a ha => add_mem_add (mem_product.mp ha).1 (mem_product.mp ha).2),
    card_product, Nat.cast_mul, pow_two]

private theorem popular (hR : 0 < R) (h : (E.card:ℝ)^2 * R < E.addEnergy E) :
    ∃ H ⊆ E+E, R / 2 ≤ (H.card : ℝ) ∧
      ∀ t ∈ H, R / 2 ≤ ((slice E t).card : ℝ) := by
  let H := (E+E).filter fun t => R/2 ≤ ((slice E t).card : ℝ)
  refine ⟨H, filter_subset _ _, ?_, fun t ht => (mem_filter.mp ht).2⟩
  have he : E.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at h
  have hn : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  have hi (t : ℕ) (_ : t ∈ E+E) :
      ((slice E t).card : ℝ)^2 ≤
        (R/2) * (slice E t).card + if R/2 ≤ ((slice E t).card : ℝ) then (E.card:ℝ)^2 else 0 := by
    have ht : ((slice E t).card : ℝ) ≤ E.card := Nat.cast_le.mpr
      (card_le_card fun _ ha => (slice_mem.mp ha).1)
    split_ifs with hy
    · exact (pow_le_pow_left₀ (by positivity) ht 2).trans (le_add_of_nonneg_left (by positivity))
    · rw [add_zero,pow_two]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hy) (by positivity)
  have hs := sum_le_sum hi
  rw [sum_add_distrib, ← mul_sum, sum_slices, ← sum_filter, sum_const, nsmul_eq_mul] at hs
  have hsq : ((E.addEnergy E : ℕ) : ℝ) =
      ∑ t ∈ E+E, ((slice E t).card : ℝ)^2 := by
    simp only [slice_card, addEnergy_eq_sum_sq', Nat.cast_sum, Nat.cast_pow]
  rw [← hsq] at hs
  apply le_of_mul_le_mul_right _ (pow_pos hn 2)
  unfold H
  linarith only [h, hs]

private def reflected (S : Finset (ZMod p)) (t : ZMod p) :=
  S.filter fun a => t-a ∈ S

private def rich [NeZero p] (S : Finset (ZMod p)) :=
  univ.filter fun t => 49*p ≤ 100*(reflected S t).card

private theorem rich_card (hp : p.Prime) [NeZero p] (hp' : 100 ≤ p) (S : Finset (ZMod p))
    (hs : 1000*S.card ≤ 501*p) :
    10*(rich S).card ≤ 3*p := by
  let T := rich S
  by_cases ht : T.Nonempty
  · let d := fun a : ZMod p × ZMod p => a.1 - a.2
    have hg (u : ZMod p) (hu : u ∈ T + -T) :
        479*p ≤ 1000*((S ×ˢ S).filter fun a => d a = u).card := by
      obtain ⟨t,ht,v,hv,rfl⟩ := mem_add.mp hu
      obtain ⟨s,hs',rfl⟩ := mem_neg.mp hv
      have h₁ : 49*p ≤ 100*(reflected S t).card := (mem_filter.mp ht).2
      have h₂ : 49*p ≤ 100*(reflected S s).card := (mem_filter.mp hs').2
      have h₃ : (reflected S t ∪ reflected S s).card ≤ S.card :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have h₄ := card_union_add_card_inter (reflected S t) (reflected S s)
      have h₅ : (reflected S t ∩ reflected S s).card ≤
          ((S ×ˢ S).filter fun a => d a = t + -s).card := by
        apply card_le_card_of_injOn (fun x => (t-x,s-x))
        · intro x hx
          obtain ⟨ha,hb⟩ := mem_inter.mp hx
          exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩,
            by dsimp [d]; ring⟩
        · intro a _ b _ hab
          exact sub_right_injective (show t - a = t - b from congrArg Prod.fst hab)
      omega
    have hw := sum_le_sum hg
    rw [sum_const, smul_eq_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter] at hw
    have hu := hw.trans (Nat.mul_le_mul_left 1000 (card_filter_le _ _))
    rw [card_product] at hu
    have hb := ZMod.cauchy_davenport hp ht (neg_nonempty_iff.mpr ht)
    rw [card_neg] at hb
    have ht' : 100 * (T + -T).card ≤ 55 * p := by
      apply Nat.le_of_mul_le_mul_right _ hp.pos
      have hs₂ := Nat.mul_le_mul hs hs
      nlinarith only [hs₂, hu, Nat.zero_le (p*p)]
    change 10*T.card ≤ 3*p
    omega
  · change 10*T.card ≤ 3*p
    simp [not_nonempty_iff_eq_empty.mp ht]

private def mass (E : Finset ℕ) (S : Finset (ZMod p)) :=
  (E.filter fun x : ℕ => (x : ZMod p) ∈ S).card

/-- A lower bound for the collision probability by completing squares. -/
private theorem tangent (hp : p.Prime) (he : E.Nonempty)
    (S : Finset (ZMod p)) (k : ℝ) :
    2*k*((mass E S : ℝ)/E.card)*(Real.log p / p) ≤
      weighted E p + (k^2*S.card/p)*(Real.log p / p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f := fun x : ℕ => (x : ZMod p)
  have hpe : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hn : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have ha (z : ZMod p) (_ : z ∈ S) :
      2*k*(E.card:ℝ)*p*freq E f z ≤
        (p:ℝ)^2*(freq E f z:ℝ)^2 + k^2*(E.card:ℝ)^2 := by
    linarith only [sq_nonneg ((p : ℝ)*freq E f z - k*E.card)]
  have hs := sum_le_sum ha
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hs
  have hm : (∑ z ∈ S, (freq E f z:ℝ)) = mass E S := by
    rw [← Nat.cast_sum]
    unfold freq
    rw [sum_card_fiberwise_eq_card_filter]
    rfl
  rw [hm] at hs
  have hu : (∑ z ∈ S, (freq E f z:ℝ)^2) ≤ (sameResidue E p:ℝ) := by
    rw [sameResidue_eq_collisions,collisions,Nat.cast_sum]
    simp only [Nat.cast_pow]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hb : 2*k*((mass E S : ℝ)/E.card) ≤
      (p:ℝ)*((sameResidue E p:ℝ)/E.card^2) + k^2*S.card/p := by
    apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hn 2) hpe)
    have hv := hs.trans (add_le_add_right (mul_le_mul_of_nonneg_left hu (sq_nonneg (p:ℝ))) _)
    convert hv using 1 <;> field_simp <;> ring
  refine (mul_le_mul_of_nonneg_right hb (div_nonneg hl hpe.le)).trans_eq ?_
  rw [add_mul, weighted]
  congr 1
  field_simp
  ring

private theorem slice_mass [NeZero p] (h : ℕ)
    (hc : ConditionC E D (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => - (y : ZMod p))) :
    let S := (D.image fun y : ℕ => - (y : ZMod p))ᶜ
    (slice E h).card ≤ mass (slice E h) (reflected S (h:ZMod p)) + 2*p := by
  let S := (D.image fun y : ℕ => - (y : ZMod p))ᶜ
  let bad := E.filter fun x : ℕ => (x : ZMod p) ∉ S
  have hb : bad.card ≤ p := by
    rw [← ZMod.card p, ← card_univ]
    apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) (fun _ _ => mem_univ _)
    intro x hx y hy e
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    obtain ⟨d,hd,eq⟩ := mem_image.mp (not_not.mp (mt mem_compl.mpr hb))
    exact hc.1 hx (mem_filter.mp hy).1 hd eq.symm (e.symm.trans eq.symm)
  let V := (slice E h).filter fun x : ℕ => (x : ZMod p) ∈ reflected S (h:ZMod p)
  have hu : slice E h ⊆ V ∪ (bad ∪ bad.image (fun y => h-y)) := by
    intro x hx
    obtain ⟨hx',y,hy,eq⟩ := slice_mem.mp hx
    by_cases hb₁ : (x : ZMod p) ∈ S
    · by_cases hb₂ : (y : ZMod p) ∈ S
      · apply mem_union_left
        apply mem_filter.mpr
        refine ⟨hx,mem_filter.mpr ⟨hb₁,?_⟩⟩
        rwa [← eq,Nat.cast_add,add_sub_cancel_left]
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨y,mem_filter.mpr ⟨hy,hb₂⟩,by omega⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx',hb₁⟩))
  refine (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add hb (card_image_le.trans hb))

private theorem slice_local (hp : p.Prime) [NeZero p] {h : ℕ} (hR : 0 < R)
    (hr : R/2 ≤ ((slice E h).card : ℝ))
    (hc : ConditionC E D (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => - (y : ZMod p)))
    (hs : 1000*(D.image fun y : ℕ => - (y : ZMod p))ᶜ.card ≤ 501*p) :
    let S := (D.image fun y : ℕ => - (y : ZMod p))ᶜ
    (3054/10)*(Real.log p / p) ≤ 150*weighted (slice E h) p +
      (2400/R)*Real.log p + 6*(if (h:ZMod p) ∈ rich S then (1:ℝ) else 0)*(Real.log p / p) := by
  intro S
  let I := reflected S (h:ZMod p)
  let a : ℝ := if (h:ZMod p) ∈ rich S then 1 else 0
  let n : ℝ := (slice E h).card
  let w := Real.log p / p
  have hn : 0 < n := (half_pos hR).trans_le hr
  have hpe : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hw : 0 ≤ w := div_nonneg hl hpe.le
  have hi : (2:ℝ)^2 * I.card / p ≤ 1964/1000 + (4/100)*a := by
    rw [div_le_iff₀ hpe]
    unfold a
    split_ifs with hh
    · have ht : I.card ≤ S.card := card_filter_le _ _
      have hb : 1000*(I.card:ℝ) ≤ 501*p := by
        exact_mod_cast (Nat.mul_le_mul_left 1000 ht).trans hs
      linarith only [hb]
    · have ht : 100*I.card < 49*p := lt_of_not_ge fun ht => hh (mem_filter.mpr ⟨mem_univ _,ht⟩)
      have hb : 100*(I.card:ℝ) < 49*p := by exact_mod_cast ht
      linarith only [hb,hpe]
  have ht := tangent hp (E := slice E h) (card_pos.mp (Nat.cast_pos.mp hn)) I 2
  have hm : 1 ≤ (mass (slice E h) I:ℝ)/n + 2*p/n := by
    rw [← add_div,le_div_iff₀ hn, one_mul]
    dsimp [n,I,S]
    exact_mod_cast slice_mass h hc
  have he : 2*(p:ℝ)/n * w ≤ (2*2/R)*Real.log p := by
    calc
      _ = (2/n)*Real.log p := by unfold w; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        rw [div_le_div_iff₀ hn hR]
        change R/2 ≤ n at hr
        linarith only [hr]) hl
  change (3054/10)*w ≤ 150*weighted (slice E h) p + (2400/R)*Real.log p + 6*a*w
  change 2*2*((mass (slice E h) I : ℝ)/n)*w ≤ weighted (slice E h) p +
    (2^2*I.card/p)*w at ht
  have ht₁ := mul_le_mul_of_nonneg_right hi hw
  have ht₂ := mul_le_mul_of_nonneg_right hm hw
  simp only [div_eq_mul_inv] at ht ht₁ ht₂ he ⊢
  linarith only [ht,ht₁,ht₂,he]

private theorem prime_local (hp : p.Prime) (hp' : 100 ≤ p) (hR : 0 < R)
    (hh : 0 < (H.card:ℝ))
    (hr : ∀ t ∈ H, R/2 ≤ ((slice E t).card : ℝ))
    (hc : ConditionC E D (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => - (y : ZMod p)))
    (hs : 499*p ≤ 1000*(D.image fun y : ℕ => - (y : ZMod p)).card) :
    (H.card:ℝ) * ((3027/10)*(Real.log p / p)) ≤
      150 * (∑ t ∈ H, weighted (slice E t) p) +
      H.card * ((2400/R)*Real.log p + weighted H p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let S := (D.image fun y : ℕ => - (y : ZMod p))ᶜ
  let T := rich S
  let w := Real.log p / p
  have hs' : 1000*S.card ≤ 501*p := by
    unfold S
    rw [card_compl, ZMod.card]
    omega
  have hpe : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hw : 0 ≤ w := div_nonneg hl hpe.le
  have ht : (3:ℝ)^2*T.card/p ≤ 27/10 := by
    rw [div_le_iff₀ hpe]
    have ht' : 10*(T.card:ℝ) ≤ 3*p := by exact_mod_cast rich_card hp hp' S hs'
    linarith only [ht']
  have hv := tangent hp (E := H) (card_pos.mp (Nat.cast_pos.mp hh)) T 3
  have hb : 6*(mass H T:ℝ)*w ≤ H.card * (weighted H p + (27/10)*w) := by
    have hb' := hv.trans (add_le_add_left (mul_le_mul_of_nonneg_right ht hw) _)
    convert mul_le_mul_of_nonneg_left hb' hh.le using 1
    dsimp [w]
    field_simp
    ring
  have hs₁ := sum_le_sum (s := H) fun t ht => slice_local hp hR (hr t ht) hc hs'
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, ← sum_mul, ← mul_sum, sum_boole] at hs₁
  unfold w T S mass at hb
  linarith only [hs₁, hb]

private theorem collision_upper {A : Finset ℕ} (hR : 0 < R) (hr : R/2 ≤ (A.card:ℝ))
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : 0 < X) (hd : ∀ x ∈ A, x ≤ X) :
    ∑ p ∈ P, weighted A p ≤
      Real.log X + (∑ p ∈ P, Real.log p) * (2 / R) := by
  have hn := (half_pos hR).trans_le hr
  have hl : 0 ≤ ∑ p ∈ P, Real.log p := sum_nonneg fun p hp =>
    Real.log_nonneg (by exact_mod_cast (hP p hp).pos)
  refine (weighted_upper (card_pos.mp (Nat.cast_pos.mp hn)) hP hX
    (fun x hx _ _ => (hd x hx).trans (Nat.le_add_left _ _))).trans ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hl
  rw [div_le_div_iff₀ hn hR]
  linarith only [hr]

/-- Additive energy with arbitrary real threshold R. P consists of primes at
least 100 on which the negatives of D occupy at least 49.9% of all residues.
The inequality on the two sums of prime weights is explicit and finite. -/
theorem energy_regular (hX : 0 < X) (hd : ∀ x ∈ E, x ≤ X) (hR : 0 < R)
    (hP : ∀ p ∈ P, Nat.Prime p) (hp' : ∀ p ∈ P, 100 ≤ p)
    (hc : ∀ p ∈ P, ConditionC E D (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => - (y : ZMod p)))
    (hs : ∀ p ∈ P, 499*p ≤ 1000*(D.image fun y : ℕ => - (y : ZMod p)).card)
    (hW : 150*Real.log X + Real.log (2*(X:ℝ)) +
      (2702/R)*(∑ p ∈ P, Real.log p) < (3027/10)*(∑ p ∈ P, Real.log p / p)) :
    (E.addEnergy E : ℝ) ≤ (E.card:ℝ)^2 * R := by
  by_contra! hf
  obtain ⟨H,hsub,hH,hr⟩ := popular hR hf
  have hh := (half_pos hR).trans_le hH
  have hd' (t : ℕ) (ht : t ∈ H) : t ≤ 2*X := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (hsub ht)
    rw [two_mul]
    exact Nat.add_le_add (hd a ha) (hd b hb)
  have h₁ := collision_upper hR hH hP (show 0 < 2*X by omega) hd'
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₁
  have h₂ := sum_le_sum (s := H) fun t ht =>
    collision_upper hR (hr t ht) hP hX (fun x hx => hd x (slice_mem.mp hx).1)
  rw [sum_const, nsmul_eq_mul, sum_comm] at h₂
  have h₃ := sum_le_sum (s := P) fun p hp =>
    prime_local (hP p hp) (hp' p hp) hR hh hr (hc p hp) (hs p hp)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_add_distrib, ← mul_sum] at h₃
  have h₄ := mul_lt_mul_of_pos_left hW hh
  have h₅ := mul_le_mul_of_nonneg_left h₁ hh.le
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ h₅
  linarith only [h₂,h₃,h₄,h₅]

private theorem loss_local (hp : p.Prime) (he : E.Nonempty)
    (hbad : ¬ 499*p ≤ 1000*(D.image fun y : ℕ => - (y : ZMod p)).card) :
    Real.log p / p ≤ 250000*(discrepancy E D D p * Real.log p) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let S := (D.image fun y : ℕ => - (y : ZMod p))ᶜ
  have hlarge : 501*p < 1000*S.card := by
    unfold S
    rw [card_compl, ZMod.card]
    omega
  have hpe : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have ht : 501*(p:ℝ) < 1000*(S.card:ℝ) := by exact_mod_cast hlarge
  have hd : 1/500 ≤ 2*(S.card:ℝ)/p - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hpe]
    linarith only [ht]
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/500) hd 2
  rw [sub_sq_comm] at ha
  have hb := bias_one E (fun x : ℕ => (x : ZMod p)) S p (ZMod.card p) he hp.pos
  have hc : (1/500:ℝ)^2 ≤ (p:ℝ)*discrepancy E D D p := by
    rw [discrepancy, dif_pos hp.pos]
    refine (ha.trans hb).trans (mul_le_mul_of_nonneg_left ?_ hpe.le)
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hu : 1/(p:ℝ) ≤ 250000*discrepancy E D D p := by
    rw [div_le_iff₀ hpe]
    linarith only [hc]
  convert mul_le_mul_of_nonneg_right hu hl using 1 <;> ring

private theorem discrepancy_nonneg (hp : p.Prime) :
    0 ≤ discrepancy E D D p * Real.log p := by
  apply mul_nonneg _ (Real.log_nonneg (by exact_mod_cast hp.pos))
  rw [discrepancy, dif_pos hp.pos]
  exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The total lost weight from discarding primes at which the second side
occupies less than 49.9% of the residues. The larger set Q is used for the
collision bound. This keeps its diagonal cost separate from that of P. -/
theorem regular_weight {Q : Finset ℕ} (hX : 0 < X) (he : E.Nonempty) (hd : D.Nonempty)
    (ha : ∀ x ∈ E, x ≤ X) (hb : ∀ x ∈ D, x ≤ X)
    (hpq : P ⊆ Q) (hQ : ∀ p ∈ Q, Nat.Prime p)
    (hc : ∀ p ∈ Q, ConditionC E D (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => - (y : ZMod p))) :
    let G := P.filter (fun p => 499*p ≤ 1000*(D.image fun y : ℕ => - (y : ZMod p)).card)
    (∑ p ∈ P, Real.log p / p) -
      250000*(2*Real.log X + (∑ p ∈ Q, Real.log p)*(5/(E.card:ℝ)+1/(D.card:ℝ)) -
        4*(∑ p ∈ Q, Real.log p / p)) ≤ (∑ p ∈ G, Real.log p / p) := by
  intro G
  have ht := discrepancy_budget he hd (Subset.refl D) hX hX
    (fun x hx _ _ => (ha x hx).trans (Nat.le_add_left _ _))
    (fun x hx _ _ => (hb x hx).trans (Nat.le_add_left _ _)) hQ hc
  have hw : (∑ p ∈ P, discrepancy E D D p * Real.log p) ≤
      (∑ p ∈ Q, discrepancy E D D p * Real.log p) :=
    sum_le_sum_of_subset_of_nonneg hpq (fun p hp _ => discrepancy_nonneg (hQ p hp))
  have hl (p : ℕ) (hp : p ∈ P) :
      Real.log p / p ≤
      (if 499*p ≤ 1000*(D.image fun y : ℕ => - (y : ZMod p)).card then Real.log p / p else 0)
        + 250000 * (discrepancy E D D p * Real.log p) := by
    split_ifs with h
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (discrepancy_nonneg (hQ p (hpq hp))))
    · rw [zero_add]
      exact loss_local (hQ p (hpq hp)) he h
  have hl' := sum_le_sum hl
  rw [sum_add_distrib, ← sum_filter, ← mul_sum] at hl'
  unfold G
  linarith only [hl',hw,ht]

/-- Finite additive energy bound using only the two cardinalities, the
diameter bound, condition (C), and numerical sums over two prime sets.
Use P for the short cutoff and Q for the longer cutoff. -/
theorem energy_bound {Q : Finset ℕ} (hX : 0 < X) (he : E.Nonempty) (hd : D.Nonempty)
    (ha : ∀ x ∈ E, x ≤ X) (hb : ∀ x ∈ D, x ≤ X) (hR : 0 < R)
    (hpq : P ⊆ Q) (hQ : ∀ p ∈ Q, Nat.Prime p) (hp' : ∀ p ∈ P, 100 ≤ p)
    (hc : ∀ p ∈ Q, ConditionC E D (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => - (y : ZMod p)))
    (hW : 150*Real.log X + Real.log (2*(X:ℝ)) + (2702/R)*(∑ p ∈ P, Real.log p) <
      (3027/10)*((∑ p ∈ P, Real.log p / p) -
        250000*(2*Real.log X + (∑ p ∈ Q, Real.log p)*(5/(E.card:ℝ)+1/(D.card:ℝ)) -
          4*(∑ p ∈ Q, Real.log p / p)))) :
    (E.addEnergy E : ℝ) ≤ (E.card:ℝ)^2 * R := by
  let G := P.filter (fun p => 499*p ≤ 1000*(D.image fun y : ℕ => - (y : ZMod p)).card)
  have hg : G ⊆ P := filter_subset _ _
  refine energy_regular (P := G) (D := D) hX ha hR (fun p h => hQ p (hpq (hg h)))
    (fun p h => hp' p (hg h)) (fun p h => hc p (hpq (hg h))) (fun _ h => (mem_filter.mp h).2) ?_
  have hl : (∑ p ∈ G, Real.log p) ≤ ∑ p ∈ P, Real.log p :=
    sum_le_sum_of_subset_of_nonneg hg (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (hQ p (hpq hp)).pos))
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hl (by positivity)) _)
    (hW.trans_le (mul_le_mul_of_nonneg_left (regular_weight hX he hd ha hb hpq hQ hc) (by norm_num)))

end Erdos432.Leak
end

/-! ## 27. A two-coordinate majorant for the prime weights -/

section
/-!
A finite averaging step for two distinguished coordinates of a Maynard sieve.
The remaining coordinates form a tuple indexed by Fin k. No distribution theorem
or asymptotic estimate is assumed in the averaging and prime restriction lemmas.
-/
namespace Erdos432.PairMajorant
noncomputable section

abbrev Tuple (k : ℕ) := Fin k → ℕ
abbrev Pair := ℕ × ℕ

/-- The weights on squarefree tuples after the change from λ to y. -/
def pairWeight (v : Pair) : ℝ := 1 / ((v.1.totient : ℝ) * v.2.totient)

def tupleWeight {k : ℕ} (u : Tuple k) : ℝ := 1 / ∏ l, ((u l).totient : ℝ)

theorem pairWeight_nonneg (v : Pair) : 0 ≤ pairWeight v := by
  unfold pairWeight
  positivity

theorem tupleWeight_nonneg {k : ℕ} (u : Tuple k) : 0 ≤ tupleWeight u := by
  exact div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- The common set of pairs drops the mutual coprimality tests.
In the application all individual variables are squarefree and coprime to W.
The fibre reinstates the tests for the entire tuple. -/
structure Data (k : ℕ) where
  outer : Finset (Tuple k)
  pairs : Finset Pair
  fibre : Tuple k → Finset Pair
  sub : ∀ u ∈ outer, fibre u ⊆ pairs
  R : ℕ
  bounds : ∀ v ∈ pairs, (0 < v.1 ∧ v.1 ≤ R) ∧ (0 < v.2 ∧ v.2 ≤ R)
  F : Tuple k → Pair → ℝ
  Q : Pair → ℝ
  rho : Tuple k → ℝ
  hQ : ∀ v ∈ pairs, 0 ≤ Q v ∧ Q v ≤ 1
  hrho : ∀ u ∈ outer, 0 ≤ rho u
  hF : ∀ u ∈ outer, ∀ v ∈ pairs, 0 ≤ F u v ∧ F u v ≤ rho u * Q v

namespace Data
variable {k : ℕ} (D : Data k)

def mass (u : Tuple k) : ℝ := ∑ v ∈ D.fibre u, pairWeight v * D.Q v

def mass₀ : ℝ := ∑ v ∈ D.pairs, pairWeight v * D.Q v

def moment (u : Tuple k) : ℝ := ∑ v ∈ D.fibre u, pairWeight v * D.F u v

def moment₀ (u : Tuple k) : ℝ := ∑ v ∈ D.pairs, pairWeight v * D.F u v

def ratio (u : Tuple k) : ℝ := D.moment u / D.mass u

/-- Values outside the allowed fibres are ignored in every sum below. -/
def major (u : Tuple k) (v : Pair) : ℝ := D.ratio u * D.Q v

theorem mass_nonneg (u : Tuple k) (hu : u ∈ D.outer) : 0 ≤ D.mass u :=
  Finset.sum_nonneg fun v hv =>
    mul_nonneg (pairWeight_nonneg v) (D.hQ v (D.sub u hu hv)).1

theorem mass_le (u : Tuple k) (hu : u ∈ D.outer) : D.mass u ≤ D.mass₀ :=
  Finset.sum_le_sum_of_subset_of_nonneg (D.sub u hu) fun v hv _ =>
    mul_nonneg (pairWeight_nonneg v) (D.hQ v hv).1

theorem moment_nonneg (u : Tuple k) (hu : u ∈ D.outer) : 0 ≤ D.moment u :=
  Finset.sum_nonneg fun v hv =>
    mul_nonneg (pairWeight_nonneg v) (D.hF u hu v (D.sub u hu hv)).1

theorem moment_le (u : Tuple k) (hu : u ∈ D.outer) : D.moment u ≤ D.moment₀ u :=
  Finset.sum_le_sum_of_subset_of_nonneg (D.sub u hu) fun v hv _ =>
    mul_nonneg (pairWeight_nonneg v) (D.hF u hu v hv).1

theorem moment_le_mul (u : Tuple k) (hu : u ∈ D.outer) :
    D.moment u ≤ D.rho u * D.mass u := by
  unfold mass moment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  rw [mul_left_comm (D.rho u)]
  exact mul_le_mul_of_nonneg_left (D.hF u hu v (D.sub u hu hv)).2 (pairWeight_nonneg v)

theorem ratio_mul_mass (u : Tuple k) (hu : u ∈ D.outer) :
    D.ratio u * D.mass u = D.moment u := by
  by_cases h : D.mass u = 0
  · rw [h, mul_zero]
    exact le_antisymm (D.moment_nonneg u hu) (by simpa [h] using D.moment_le_mul u hu)
  · exact div_mul_cancel₀ _ h

theorem ratio_bounds (u : Tuple k) (hu : u ∈ D.outer) :
    0 ≤ D.ratio u ∧ D.ratio u ≤ D.rho u := by
  refine ⟨div_nonneg (D.moment_nonneg u hu) (D.mass_nonneg u hu), ?_⟩
  rcases (D.mass_nonneg u hu).eq_or_lt with h|h
  · simpa [ratio, ← h] using D.hrho u hu
  · exact (div_le_iff₀ h).mpr (D.moment_le_mul u hu)

theorem major_bounds (u : Tuple k) (hu : u ∈ D.outer) (v : Pair) (hv : v ∈ D.fibre u) :
    0 ≤ D.major u v ∧ D.major u v ≤ D.rho u := by
  have hr := D.ratio_bounds u hu
  have hq := D.hQ v (D.sub u hu hv)
  exact ⟨mul_nonneg hr.1 hq.1, (mul_le_of_le_one_right hr.1 hq.2).trans hr.2⟩

/-- The discrete replacement preserves the exact weighted fibre sum. -/
theorem preserve (u : Tuple k) (hu : u ∈ D.outer) :
    (∑ v ∈ D.fibre u, pairWeight v * D.major u v) =
      ∑ v ∈ D.fibre u, pairWeight v * D.F u v := by
  change _ = D.moment u
  rw [← D.ratio_mul_mass u hu]
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _

/-- Quadratic cost on one fibre, including empty fibres. -/
theorem fibre_energy (u : Tuple k) (hu : u ∈ D.outer) :
    (∑ v ∈ D.fibre u, pairWeight v * D.major u v ^ 2) ≤
      D.moment₀ u ^ 2 / D.mass₀ + D.rho u ^ 2 * (D.mass₀ - D.mass u) := by
  have h := D.ratio_bounds u hu
  have hM := D.mass_le u hu
  calc
    _ ≤ D.ratio u ^ 2 * D.mass u := by
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v hv
      have hq := D.hQ v (D.sub u hu hv)
      rw [major, mul_pow, mul_left_comm (D.ratio u ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)])
          (sq_nonneg _)) (pairWeight_nonneg _)
    _ ≤ 2 * D.ratio u * D.moment₀ u - D.ratio u ^ 2 * D.mass₀ +
          D.rho u ^ 2 * (D.mass₀ - D.mass u) := by
      have hex := mul_le_mul_of_nonneg_left (D.moment_le u hu) h.1
      rw [← D.ratio_mul_mass u hu] at hex
      have hs : D.ratio u ^ 2 ≤ D.rho u ^ 2 := by nlinarith [D.hrho u hu]
      linarith only [hex, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hM)]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      rcases (D.mass_nonneg u hu).trans hM |>.eq_or_lt with h₀ | h₀
      · have hr : D.ratio u = 0 := by
          have hm : D.mass u = 0 := le_antisymm (hM.trans h₀.ge) (D.mass_nonneg u hu)
          simp [ratio, hm]
        simp [hr, ← h₀]
      · rw [le_div_iff₀ h₀]
        linarith only [sq_nonneg (D.ratio u * D.mass₀ - D.moment₀ u)]

def energy (Y : Tuple k → Pair → ℝ) : ℝ :=
  ∑ u ∈ D.outer, tupleWeight u * ∑ v ∈ D.fibre u, pairWeight v * Y u v ^ 2

def main : ℝ := (∑ u ∈ D.outer, tupleWeight u * D.moment₀ u ^ 2) / D.mass₀

def loss : ℝ :=
  ∑ u ∈ D.outer, tupleWeight u * D.rho u ^ 2 * (D.mass₀ - D.mass u)

/-- The cost separates into an unrestricted quadratic sum and a coprimality error. -/
theorem energy_le : D.energy D.major ≤ D.main + D.loss := by
  unfold energy main loss
  rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  rw [← div_eq_mul_inv, mul_div_assoc, mul_assoc (tupleWeight u) (D.rho u ^ 2), ← mul_add]
  exact mul_le_mul_of_nonneg_left (D.fibre_energy u hu) (tupleWeight_nonneg u)

/-- The loss is exactly the difference between a product sum and the same sum
with joint coprimality enforced on the indicated two variables. -/
theorem loss_eq :
    D.loss =
      (∑ u ∈ D.outer, ∑ v ∈ D.pairs,
        tupleWeight u * pairWeight v * (D.rho u ^ 2 * D.Q v)) -
      ∑ u ∈ D.outer, ∑ v ∈ D.fibre u,
        tupleWeight u * pairWeight v * (D.rho u ^ 2 * D.Q v) := by
  unfold loss mass₀ mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

/-- The Maynard inverse transform in the coordinates (d, i, j).
The support is imposed by the two finite sets, not an extra condition on d. -/
def lam (Y : Tuple k → Pair → ℝ) (d : Tuple k) (i j : ℕ) : ℝ :=
  ((∏ l, (ArithmeticFunction.moebius (d l) : ℝ) * (d l : ℝ)) *
    ((ArithmeticFunction.moebius i : ℝ) * (i : ℝ)) *
    ((ArithmeticFunction.moebius j : ℝ) * (j : ℝ))) *
    ∑ u ∈ D.outer, if ∀ l, d l ∣ u l then
      tupleWeight u * ∑ v ∈ D.fibre u,
        if i ∣ v.1 ∧ j ∣ v.2 then pairWeight v * Y u v else 0
      else 0

theorem lam_one_one (d : Tuple k) : D.lam D.major d 1 1 = D.lam D.F d 1 1 := by
  unfold lam
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [one_dvd, and_self, if_true, D.preserve u hu]

theorem lam_zero (Y : Tuple k → Pair → ℝ) (d : Tuple k) (i j : ℕ)
    (h : D.R < i ∨ D.R < j) : D.lam Y d i j = 0 := by
  unfold lam
  suffices (∑ u ∈ D.outer, if ∀ l, d l ∣ u l then
      tupleWeight u * ∑ v ∈ D.fibre u,
        if i ∣ v.1 ∧ j ∣ v.2 then pairWeight v * Y u v else 0
      else 0) = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro u hu
  split
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v hv => ?_)
    apply if_neg
    intro hd
    have hb := D.bounds v (D.sub u hu hv)
    rcases h with hi | hj
    · exact (not_le.mpr hi) ((Nat.le_of_dvd hb.1.1 hd.1).trans hb.1.2)
    · exact (not_le.mpr hj) ((Nat.le_of_dvd hb.2.1 hd.2).trans hb.2.2)
  · rfl

/-- The square of the divisor sum for all k+2 shifts. -/
def weight (Y : Tuple k → Pair → ℝ) (h : Tuple k) (r s n : ℕ) : ℝ :=
  (∑ d ∈ Fintype.piFinset (fun l => (n + h l).divisors),
    ∑ i ∈ (n+r).divisors, ∑ j ∈ (n+s).divisors, D.lam Y d i j) ^ 2

/-- On a row where both distinguished shifts are primes bigger than the
cutoff, only (1,1) can contribute in these coordinates. -/
theorem weight_eq (h : Tuple k) (r s n : ℕ)
    (hr : D.R < n+r) (hs : D.R < n+s)
    (pr : Nat.Prime (n+r)) (ps : Nat.Prime (n+s)) :
    D.weight D.major h r s n = D.weight D.F h r s n := by
  unfold weight
  apply congrArg (· ^ 2)
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => ?_
  rcases (Nat.dvd_prime pr).mp (Nat.mem_divisors.mp hi).1 with rfl|rfl
  · rcases (Nat.dvd_prime ps).mp (Nat.mem_divisors.mp hj).1 with rfl|rfl
    · exact D.lam_one_one d
    · rw [D.lam_zero _ _ _ _ (Or.inr hs), D.lam_zero _ _ _ _ (Or.inr hs)]
  · rw [D.lam_zero _ _ _ _ (Or.inl hr), D.lam_zero _ _ _ _ (Or.inl hr)]

def pairSum (T : Finset ℕ) (h : Tuple k) (r s : ℕ) : ℝ :=
  ∑ n ∈ T, if Nat.Prime (n+r) ∧ Nat.Prime (n+s) then D.weight D.F h r s n else 0

theorem pairSum_le (T : Finset ℕ) (h : Tuple k) (r s : ℕ)
    (hT : ∀ n ∈ T, D.R < n+r ∧ D.R < n+s) :
    D.pairSum T h r s ≤ ∑ n ∈ T, D.weight D.major h r s n := by
  apply Finset.sum_le_sum
  intro n hn
  split
  · next hp => exact (D.weight_eq h r s n (hT n hn).1 (hT n hn).2 hp.1 hp.2).ge
  · exact sq_nonneg _

/-- Only a first-moment upper bound on the new weight is needed. -/
theorem pair_bound (T : Finset ℕ) (h : Tuple k) (r s : ℕ)
    (hT : ∀ n ∈ T, D.R < n+r ∧ D.R < n+s)
    (A E : ℝ) (hA : 0 ≤ A)
    (hS : (∑ n ∈ T, D.weight D.major h r s n) ≤ A * D.energy D.major + E) :
    D.pairSum T h r s ≤ A * (D.main + D.loss) + E :=
  (D.pairSum_le T h r s hT).trans
    (hS.trans (add_le_add (mul_le_mul_of_nonneg_left D.energy_le hA) le_rfl))


/-- A smooth test function on a tuple and two independent pairs.
In the application K is a compactly supported cutoff equal to one on both
coordinate projections of F. -/
def test (K : Pair → ℝ) (ε : ℝ) (u : Tuple k) (v w : Pair) : ℝ :=
  D.F u v * K w + ε * (D.F u w * K v)

/-- Unrestricted sums of squares, the form estimated by S1_aggregate. -/
def unrestricted (G : Tuple k → Pair → Pair → ℝ) : ℝ :=
  ∑ u ∈ D.outer, tupleWeight u * ∑ v ∈ D.pairs, ∑ w ∈ D.pairs,
      pairWeight v * pairWeight w * G u v w ^ 2

theorem polarization (K : Pair → ℝ)
    (hK : ∀ u ∈ D.outer, ∀ v ∈ D.pairs, D.F u v * K v = D.F u v) :
    D.unrestricted (D.test K 1) - D.unrestricted (D.test K (-1)) =
      4 * ∑ u ∈ D.outer, tupleWeight u * D.moment₀ u ^ 2 := by
  unfold unrestricted moment₀
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← mul_sub, mul_left_comm (4 : ℝ), ← Finset.sum_sub_distrib, sq, Finset.sum_mul,
    Finset.mul_sum _ _ (4 : ℝ)]
  apply congrArg (tupleWeight u * ·)
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  unfold test
  calc
    _ = 4 * (pairWeight v * (D.F u v * K v) * (pairWeight w * (D.F u w * K w))) := by ring
    _ = _ := by rw [hK u hu v hv, hK u hu w hw]

open Filter Topology

/-- Conversion of two unrestricted sum-of-squares limits to the main term.
B is the scale for the original k+2 coordinates and J is the scale for two
additional independent coordinates. -/
theorem main_limit (D : ℕ → Data k) (K : ℕ → Pair → ℝ) (B J : ℕ → ℝ)
    (hK : ∀ᶠ n in atTop, ∀ u ∈ (D n).outer, ∀ v ∈ (D n).pairs,
      (D n).F u v * K n v = (D n).F u v)
    (hJ : ∀ᶠ n in atTop, 0 < J n)
    (P M q : ℝ) (hq : 0 < q)
    (hP : Tendsto (fun n => (D n).unrestricted ((D n).test (K n) 1) / (B n * J n))
      atTop (𝓝 P))
    (hM : Tendsto (fun n => (D n).unrestricted ((D n).test (K n) (-1)) / (B n * J n))
      atTop (𝓝 M))
    (hmass : Tendsto (fun n => (D n).mass₀ / J n) atTop (𝓝 q)) :
    Tendsto (fun n => (D n).main / B n) atTop (𝓝 ((P - M) / 4 / q)) := by
  refine (((hP.sub hM).div_const 4).div hmass hq.ne').congr' ?_
  filter_upwards [hK, hJ] with n hn hj
  simp only [Pi.div_apply]
  rw [← sub_div, (D n).polarization _ hn, main]
  have hJne := hj.ne'
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring_nf
  rw [mul_assoc _ (J n) (J n)⁻¹, mul_inv_cancel₀ hJne, mul_one]

/-- Pass from the discrete upper bound to a uniform bound on the normalized
two-prime probability. C is N/W, B is the diagonal scale, and Z is the mass
of the original sieve weight. -/
theorem eventually_pair_bound (D : ℕ → Data k) (T : ℕ → Finset ℕ)
    (h : Tuple k) (r s : ℕ) (C B E Z : ℕ → ℝ) (m z c : ℝ)
    (hz : 0 < z) (hc : m / z < c)
    (hpos : ∀ᶠ n in atTop, 0 < C n ∧ 0 < B n)
    (hT : ∀ᶠ n in atTop, ∀ x ∈ T n, (D n).R < x+r ∧ (D n).R < x+s)
    (hS : ∀ᶠ n in atTop,
      (∑ x ∈ T n, (D n).weight (D n).major h r s x) ≤
        C n * (D n).energy (D n).major + E n)
    (hmain : Tendsto (fun n => (D n).main / B n) atTop (𝓝 m))
    (hloss : Tendsto (fun n => (D n).loss / B n) atTop (𝓝 0))
    (hE : Tendsto (fun n => E n / (C n * B n)) atTop (𝓝 0))
    (hZ : Tendsto (fun n => Z n / (C n * B n)) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, (D n).pairSum (T n) h r s / Z n ≤ c := by
  have hlim := (((hmain.add hloss).add hE).div hZ hz.ne')
  rw [add_zero, add_zero] at hlim
  filter_upwards [hpos, hT, hS, hZ.eventually (lt_mem_nhds hz),
    hlim.eventually (gt_mem_nhds hc)] with n hn ht hs hzn hcn
  have hprod := mul_pos hn.1 hn.2
  have hz' : 0 < Z n := by
    have hh : 0 < Z n / (C n * B n) := hzn
    exact pos_of_mul_pos_left (show 0 < Z n * (C n * B n)⁻¹ by rwa [← div_eq_mul_inv])
      (inv_nonneg.mpr hprod.le)
  have hp := (D n).pair_bound (T n) h r s ht (C n) (E n) hn.1.le hs
  refine (div_le_div_of_nonneg_right hp hz'.le).trans ?_
  refine le_of_eq_of_le ?_ hcn.le
  dsimp only
  have hC := hn.1.ne'
  have hB := hn.2.ne'
  field_simp
  ring

end Data

open Filter Topology

def total (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc n (2*n), w n x

def onePrime (w : ℕ → ℕ → ℝ) (r n : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc n (2*n), if Nat.Prime (x+r) then w n x else 0

/-- Analytic inputs for one ordered pair. There is no assumption about
the number of simultaneous prime values. The only sum over rows in the
estimate hS has no prime restriction. -/
structure PairInput (w : ℕ → ℕ → ℝ) (C B : ℕ → ℝ) (z c : ℝ) (r s : ℕ) where
  k : ℕ
  D : ℕ → Data k
  h : Tuple k
  T : ℕ → Finset ℕ
  K : ℕ → Pair → ℝ
  J : ℕ → ℝ
  E : ℕ → ℝ
  P : ℝ
  M : ℝ
  q : ℝ
  hq : 0 < q
  hconst : (P - M) / 4 / q / z < c
  hT : ∀ᶠ n in atTop, ∀ x ∈ T n, (D n).R < x+r ∧ (D n).R < x+s
  hrows : ∀ᶠ n in atTop, T n ⊆ Finset.Icc n (2*n) ∧
    ∀ x ∈ Finset.Icc n (2*n), w n x = if x ∈ T n then (D n).weight (D n).F h r s x else 0
  hK : ∀ᶠ n in atTop, ∀ u ∈ (D n).outer, ∀ v ∈ (D n).pairs,
    (D n).F u v * K n v = (D n).F u v
  hJ : ∀ᶠ n in atTop, 0 < J n
  hP : Tendsto (fun n => (D n).unrestricted ((D n).test (K n) 1) / (B n * J n))
    atTop (𝓝 P)
  hM : Tendsto (fun n => (D n).unrestricted ((D n).test (K n) (-1)) / (B n * J n))
    atTop (𝓝 M)
  hmass : Tendsto (fun n => (D n).mass₀ / J n) atTop (𝓝 q)
  hloss : Tendsto (fun n => (D n).loss / B n) atTop (𝓝 0)
  hS : ∀ᶠ n in atTop,
    (∑ x ∈ T n, (D n).weight (D n).major h r s x) ≤
      C n * (D n).energy (D n).major + E n
  hE : Tendsto (fun n => E n / (C n * B n)) atTop (𝓝 0)

/-- The unnormalized estimates needed before applying the pair argument.
All ordered pairs in one stage must use the same row weight w. -/
structure Stage (G : Finset Pattern) (c L : ℝ) where
  w : ℕ → ℕ → ℝ
  C : ℕ → ℝ
  B : ℕ → ℝ
  z : ℝ
  hz : 0 < z
  hpos : ∀ᶠ n in atTop, 0 < C n ∧ 0 < B n
  hZ : Tendsto (fun n => total w n / (C n * B n)) atTop (𝓝 z)
  hnonneg : ∀ᶠ n in atTop, ∀ x ∈ Finset.Icc n (2*n), 0 ≤ w n x
  hsafe : ∀ᶠ n in atTop, ∀ x ∈ Finset.Icc n (2*n), 0 < w n x →
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.log (Real.log (Real.log n)) →
      ∀ t : ℕ, Odd t → ¬ p ∣ x + t^2
  d : ℕ
  hsq : ∀ᶠ n in atTop, (∑ x ∈ Finset.Icc n (2*n), w n x ^ 2) ≤
    ((Real.log n) ^ d / (n : ℝ)) * (total w n)^2
  hsingle : ∀ K ∈ G, ∀ r ∈ K, ∃ a : ℝ, c / K.card < a / z ∧
    Tendsto (fun n => onePrime w r n / (C n * B n)) atTop (𝓝 a)
  pairs : ∀ K ∈ G, ∀ r ∈ K, ∀ s ∈ K, r ≠ s → PairInput w C B z (L / (K.card : ℝ)^2) r s

namespace Stage
variable {G : Finset Pattern} {c L : ℝ} (S : Stage G c L)

theorem total_pos : ∀ᶠ n in atTop, 0 < total S.w n := by
  filter_upwards [S.hpos, S.hZ.eventually (lt_mem_nhds S.hz)] with n hp hn
  have hh : 0 < total S.w n / (S.C n * S.B n) := hn
  rw [lt_div_iff₀ (mul_pos hp.1 hp.2), zero_mul] at hh
  exact hh

theorem single_bound (K : Pattern) (hK : K ∈ G) (r : ℕ) (hr : r ∈ K) :
    ∀ᶠ n in atTop, c / K.card ≤ ∑ x ∈ Finset.Icc n (2*n),
      if Nat.Prime (x+r) then S.w n x / total S.w n else 0 := by
  obtain ⟨a, ha, hlim⟩ := S.hsingle K hK r hr
  filter_upwards [S.hpos, (hlim.div S.hZ S.hz.ne').eventually (lt_mem_nhds ha)]
    with n hp hn
  refine le_trans hn.le (le_of_eq ?_)
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (mul_pos hp.1 hp.2).ne', onePrime, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp [div_eq_mul_inv]

theorem joint_bound (K : Pattern) (hK : K ∈ G)
    (r : ℕ) (hr : r ∈ K) (s : ℕ) (hs : s ∈ K) (hrs : r ≠ s) :
    ∀ᶠ n in atTop, (∑ x ∈ Finset.Icc n (2*n),
      if Nat.Prime (x+r) ∧ Nat.Prime (x+s) then S.w n x / total S.w n else 0) ≤
        L / (K.card : ℝ)^2 := by
  let A := S.pairs K hK r hr s hs hrs
  have hmain := Data.main_limit A.D A.K S.B A.J A.hK A.hJ A.P A.M A.q A.hq A.hP A.hM A.hmass
  have hpair := Data.eventually_pair_bound A.D A.T A.h r s S.C S.B A.E (total S.w)
    _ _ _ S.hz A.hconst S.hpos A.hT A.hS hmain A.hloss A.hE S.hZ
  filter_upwards [A.hrows, hpair] with n hn hb
  refine le_trans (le_of_eq ?_) hb
  rw [Data.pairSum, div_eq_mul_inv, Finset.sum_mul]
  symm
  have hzero (x : ℕ) (hx : x ∈ Finset.Icc n (2*n)) (ht : x ∉ A.T n) :
      (if Nat.Prime (x+r) ∧ Nat.Prime (x+s) then S.w n x / total S.w n else 0) = 0 := by
    simp [hn.2 x hx, ht]
  rw [← Finset.sum_subset hn.1 hzero]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hn.2 x (hn.1 hx), if_pos hx]
  split <;> simp [div_eq_mul_inv]

theorem marginals (K : Pattern) (hK : K ∈ G) :
    ∀ᶠ n in atTop, PrimeMarginals n (fun x => S.w n x / total S.w n) K c L := by
  unfold PrimeMarginals
  refine (eventually_all_finset K).mpr (S.single_bound K hK) |>.and ?_
  apply (eventually_all_finset K).mpr
  intro r hr
  apply (eventually_all_finset K).mpr
  intro s hs
  by_cases h : r = s
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  · exact (S.joint_bound K hK r hr s hs h).mono fun _ hn _ => hn

end Stage

/-- A sufficient input in terms of first moments, smooth sums, and a
concentration estimate. No lower bound on pair counts is used. -/
def MaynardInput : Prop :=
  ∃ c L : ℝ, 0 < c ∧ 0 ≤ L ∧
    ∀ (G : Finset Pattern) (H : Pattern), G.Nonempty → Groups G H → Nonempty (Stage G c L)

theorem to_l1 (h : MaynardInput) : L1Sieve := by
  obtain ⟨c,L,hc,hL,h⟩ := h
  refine ⟨c,L,hc,hL,?_⟩
  intro G H hG hH
  obtain ⟨S⟩ := h G H hG hH
  refine ⟨S.d, ?_⟩
  filter_upwards [S.total_pos, S.hnonneg, S.hsq, S.hsafe,
    (eventually_all_finset G).mpr S.marginals] with n hz hn hsq hsafe hm
  refine ⟨fun x => S.w n x / total S.w n, fun x hx => div_nonneg (hn x hx) hz.le,
    ?_, ?_, ?_, hm⟩
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hz.ne'
  · simp only [div_pow]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hz 2)]
    simpa only [div_eq_mul_inv] using hsq
  · intro x hx hpos
    apply hsafe x hx
    rw [lt_div_iff₀ hz, zero_mul] at hpos
    exact hpos

end
end Erdos432.PairMajorant
end

/-! ## 28. Counting residue classes by CRT -/

section
/-!
# Counting a sifted arithmetic progression

An unsifted progression has discrepancy at most one on an initial interval.
On imposing one more modulus, the deleted terms split into disjoint progressions
by the Chinese remainder theorem.
-/

namespace Erdos432.Sift

/-- Count integers in [0,N) congruent to a modulo d, avoiding the residues R p
for each p in P. -/
def count (N d a : ℕ) (R : ℕ → Finset ℕ) (P : Finset ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => n % d = a % d ∧ ∀ p ∈ P, n % p ∉ R p)).card

theorem count_empty (N d a : ℕ) (R : ℕ → Finset ℕ) (hd : 0 < d) :
    |(count N d a R ∅ : ℝ) - (N : ℝ) / d| ≤ 1 := by
  let S := (Finset.range N).filter (fun n => n % d = a % d)
  have he : count N d a R ∅ = S.card := by simp [count, S]
  have hlow : (Finset.range (N / d)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun q => a % d + d * q)
    · intro q hq
      have hmul := Nat.mul_le_mul_left d (Finset.mem_range.mp hq)
      change d * (q + 1) ≤ _ at hmul
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := Nat.mod_lt a hd; have := hmul.trans (Nat.mul_div_le N d); omega),
        by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]⟩
    · intro x _ y _ heq
      have := congrArg (fun n => n / d) heq
      simpa only [Nat.add_mul_div_left _ _ hd, add_right_inj] using this
  have hupp : S.card ≤ (Finset.range (N / d + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le))
    · intro x hx y hy heq
      have hxy := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      change x / d = y / d at heq
      calc
        x = x % d + d * (x / d) := (Nat.mod_add_div x d).symm
        _ = y % d + d * (y / d) := by rw [hxy, heq]
        _ = y := Nat.mod_add_div y d
  rw [Finset.card_range] at hlow hupp
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [he, abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add, add_comm (1 : ℝ)]
  constructor
  · apply (div_le_iff₀ hd').mpr
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ N hd).le.trans
      (Nat.mul_le_mul_left d (Nat.succ_le_succ hlow))
  · have hh : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      apply (le_div_iff₀ hd').mpr
      rw [mul_comm]
      exact_mod_cast Nat.mul_div_le N d
    calc
      (S.card : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by exact_mod_cast hupp
      _ ≤ (N : ℝ) / d + 1 := add_le_add hh le_rfl

theorem count_insert {N d a p : ℕ} {R : ℕ → Finset ℕ} {P : Finset ℕ}
    (h : d.Coprime p) (hR : ∀ b ∈ R p, b < p) :
    ∃ f : ℕ → ℕ, count N d a R (insert p P) +
      ∑ b ∈ R p, count N (d*p) (f b) R P = count N d a R P := by
  let f := fun b => (Nat.chineseRemainder h a b).val
  let S := (Finset.range N).filter (fun n => n % d = a % d ∧ ∀ q ∈ P, n % q ∉ R q)
  have hf (b : ℕ) (hb : b ∈ R p) (n : ℕ) :
      n % (d*p) = f b % (d*p) ↔ n % d = a % d ∧ n % p = b := by
    have hd : f b % d = a % d := (Nat.chineseRemainder h a b).property.1
    have hp : f b % p = b := Eq.trans (Nat.chineseRemainder h a b).property.2
      (Nat.mod_eq_of_lt (hR b hb))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (a := n) (b := f b) h).symm.trans
      (by unfold Nat.ModEq; rw [hd, hp])
  have ha : count N d a R (insert p P) = (S.filter fun n => n % p ∉ R p).card := by
    apply congrArg Finset.card
    ext n
    simp only [S, Finset.mem_filter, Finset.forall_mem_insert]
    exact ⟨fun ⟨hn,hd,hp,hr⟩ => ⟨⟨hn,hd,hr⟩,hp⟩,
      fun ⟨⟨hn,hd,hr⟩,hp⟩ => ⟨hn,hd,hp,hr⟩⟩
  have hb : ∑ b ∈ R p, count N (d*p) (f b) R P =
      ∑ b ∈ R p, (S.filter fun n => n % p = b).card := by
    apply Finset.sum_congr rfl
    intro b hb
    apply congrArg Finset.card
    ext n
    simp only [S, Finset.mem_filter, hf b hb]
    exact ⟨fun ⟨hn,⟨hd,hp⟩,hr⟩ => ⟨⟨hn,hd,hr⟩,hp⟩,
      fun ⟨⟨hn,hd,hr⟩,hp⟩ => ⟨hn,⟨hd,hp⟩,hr⟩⟩
  refine ⟨f, ?_⟩
  rw [ha, hb, Finset.sum_card_fiberwise_eq_card_filter S (R p) (fun n => n % p), add_comm]
  exact Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun n => n % p ∈ R p)

end Erdos432.Sift
end

/-! ## 29. Errors in the sieve recursion -/

section
/-!
# Error estimates for removing one modulus

The first estimate only uses monotonicity and nonnegativity of the counts.
The second also uses individual approximations for the excluded classes.
-/

namespace Erdos432.Sift

theorem error_short {c t B C z : ℝ} (hc : |c-B| ≤ B*C) (ht : 0 ≤ t)
    (htc : t ≤ c) (hb : 0 ≤ B) (hC : 1 ≤ C) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |t - B*(1-z)| ≤ (1+2*z)*(B*C) := by
  have hB : B ≤ B*C := le_mul_of_one_le_right hb hC
  have hBz : 0 ≤ B*z := mul_nonneg hb hz
  have hBCz := mul_le_mul_of_nonneg_right hB hz
  rw [abs_sub_le_iff]
  constructor
  · linarith only [(abs_sub_le_iff.mp hc).1, htc, hBz, hBCz]
  · linarith only [ht, hBz, hBCz, mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hz')]

theorem error_long (A : Finset ℕ) (u : ℕ → ℝ) {c t B C p : ℝ}
    (hc : |c-B| ≤ B*C) (he : t + ∑ i ∈ A, u i = c)
    (hu : ∀ i ∈ A, |u i-B/p| ≤ 2*(B*C)/p) :
    |t-B*(1-(A.card:ℝ)/p)| ≤ (1+2*((A.card:ℝ)/p))*(B*C) := by
  have hsum : |∑ i ∈ A, (u i - B/p)| ≤ ∑ _i ∈ A, 2*(B*C)/p :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hu)
  have heq : t - B*(1-(A.card:ℝ)/p) = (c-B) - ∑ i ∈ A, (u i - B/p) := by
    rw [← he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ |c-B| + |∑ i ∈ A, (u i - B/p)| := abs_sub _ _
    _ ≤ B*C + ∑ _i ∈ A, 2*(B*C)/p := add_le_add hc hsum
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Erdos432.Sift
end

/-! ## 30. An elementary logarithmic weight bound -/

section
/-! An elementary upper bound for the weighted prime sum by counting multiples. -/

namespace Erdos432.Sift
open Finset

/-- Count each distinct prime factor of each integer from 1 through Z once. -/
theorem log_multiples_bound (P : Finset ℕ) (Z : ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, ((Z / p : ℕ) : ℝ) * Real.log p) ≤ (Z:ℝ) * Real.log Z := by
  have ht (n : ℕ) (hn : n ∈ range Z) :
      (∑ p ∈ P, if p ∣ n+1 then Real.log p else 0) ≤ Real.log Z := by
    let T := P.filter fun p => p ∣ n+1
    have hs : T ⊆ (n+1).primeFactors := by
      intro p h
      obtain ⟨h,hd⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨hp p h,hd,Nat.succ_ne_zero _⟩
    have hu : (∏ p ∈ T, p) ≤ Z :=
      (Nat.le_of_dvd (Nat.succ_pos n) ((prod_dvd_prod_of_subset _ _ (fun m => m) hs).trans
        (Nat.prod_primeFactors_dvd _))).trans (mem_range.mp hn)
    have hpos (p : ℕ) (h : p ∈ T) : (0:ℝ) < p := by
      exact_mod_cast (hp p (mem_filter.mp h).1).pos
    have hu' : (∏ p ∈ T, (p:ℝ)) ≤ (Z:ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hu
    have hv := Real.log_le_log (prod_pos hpos) hu'
    rw [Real.log_prod T _ (fun p h => (hpos p h).ne')] at hv
    rw [← sum_filter]
    exact hv
  have hw := sum_le_sum ht
  rw [sum_comm, sum_const, card_range, nsmul_eq_mul] at hw
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hw
  intro p _
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]

theorem log_bound (P : Finset ℕ) (Z : ℕ) (hz : 2 ≤ Z)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Z) :
    (∑ p ∈ P, Real.log p / (p:ℝ)) ≤ 2 * Real.log Z := by
  have hz' : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have ht (p : ℕ) (h : p ∈ P) :
      (Z:ℝ) * (Real.log p / p) ≤ 2 * (((Z / p : ℕ) : ℝ) * Real.log p) := by
    obtain ⟨hpr,hle⟩ := hp p h
    have hpr' : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.pos)
    have hu : Z ≤ 2 * (Z/p) * p := by
      have h₁ := Nat.mul_le_mul_left p (show 1 ≤ Z/p from Nat.div_pos hle hpr.pos)
      have h₂ := Nat.mod_lt Z hpr.pos
      have h₃ := Nat.div_add_mod Z p
      linarith only [h₁,h₂,h₃]
    have hu' : (Z:ℝ) ≤ 2 * ((Z/p : ℕ):ℝ) * p := by exact_mod_cast hu
    rw [← mul_div_assoc, div_le_iff₀ hpr']
    linarith only [mul_le_mul_of_nonneg_right hu' hl]
  have hsum := sum_le_sum ht
  rw [← mul_sum, ← mul_sum] at hsum
  apply le_of_mul_le_mul_left _ hz'
  linarith only [hsum, log_multiples_bound P Z (fun p h => (hp p h).1)]

end Erdos432.Sift
end

/-! ## 31. Controlling the error under dilation -/

section
namespace Erdos432.Sift
open Finset Real

noncomputable def volume (R : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - ((R p).card:ℝ)/p)

noncomputable def height (P : Finset ℕ) (Z : ℕ) : ℝ :=
  1 + log Z + ∑ p ∈ P, log p / (p:ℝ)

noncomputable def cost (s : ℕ) (l X : ℝ) : ℝ := (2 * s * l / log X) ^ s

lemma prime_log {p : ℕ} (hp : 2 ≤ p) : 1/2 ≤ log p := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  have hu := log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp : (2:ℝ) ≤ p)
  linarith

lemma height_lb (P : Finset ℕ) {Z : ℕ} (hz : 2 ≤ Z) : 1 ≤ height P Z := by
  have he (p : ℕ) : 0 ≤ log p / (p:ℝ) := by
    by_cases h : p = 0
    · simp [h]
    exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
      (Nat.cast_nonneg _)
  unfold height
  linarith [prime_log hz, sum_nonneg (s := P) (fun i _ => he i)]

lemma height_ub (P : Finset ℕ) {Z : ℕ} (hz : 2 ≤ Z)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Z) : height P Z ≤ 5 * log Z := by
  unfold height
  linarith [prime_log hz, log_bound P Z hz hp]

lemma cost_base {X l : ℝ} {s : ℕ} (hx : 1 < X) (hl : 1 ≤ l) (hs : 1 ≤ s) :
    1 ≤ X * cost s l X := by
  have h₁ := log_pos hx
  have h₂ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₃ : 0 < (s:ℝ) := by linarith
  have h₄ : 0 < X := by linarith
  have ht : log X ≤ Real.exp (log X / s) * (2 * s * l) := by
    have hm := add_one_le_exp (log X / s)
    have hq : log X ≤ Real.exp (log X / s) * s :=
      (div_le_iff₀ h₃).mp (by linarith)
    exact hq.trans (mul_le_mul_of_nonneg_left (by nlinarith) (exp_pos _).le)
  have ht' : 1 ≤ Real.exp (log X / s) * (2 * s * l / log X) := by
    rw [← mul_div_assoc, one_le_div h₁]
    exact ht
  have h := one_le_pow₀ ht' (n := s)
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ h₃.ne', exp_log h₄] at h
  exact h

lemma cost_short {X l : ℝ} {s : ℕ} (hx : 1 < X) (hh : log X ≤ 2*s*l) :
    1 ≤ cost s l X :=
  one_le_pow₀ ((one_le_div (log_pos hx)).mpr hh)

lemma cost_dilate {X l p : ℝ} {s : ℕ} (hx : 1 < X) (hl : 0 ≤ l) (hs : 1 ≤ s)
    (hp : 1 < p) (hh : 2*s*log p < log X) :
    1 < X/p ∧ cost s l (X/p) ≤ 2 * cost s l X := by
  have hp' : 0 < p := by linarith
  have hx' : 0 < X := by linarith
  have hX := log_pos hx
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : log p < log X := by nlinarith [log_pos hp]
  have h₃ : 1 < X/p := (one_lt_div hp').mpr ((log_lt_log_iff hp' hx').mp h₂)
  refine ⟨h₃, ?_⟩
  have h₄ := one_add_mul_le_pow (a := -(log p/log X))
    (by linarith [(div_lt_one hX).mpr h₂]) s
  have h₅ : 1/2 ≤ (log (X/p) / log X)^s := by
    rw [log_div hx'.ne' hp'.ne', sub_div, div_self hX.ne', sub_eq_add_neg]
    refine le_trans ?_ h₄
    rw [mul_neg, ← mul_div_assoc]
    have h₆ : (s:ℝ) * log p / log X ≤ 1/2 := (div_le_iff₀ hX).mpr (by linarith)
    linarith
  have hc : 0 ≤ cost s l (X/p) := by
    have := log_pos h₃
    unfold cost
    positivity
  have he : cost s l (X/p) * (log (X/p) / log X)^s = cost s l X := by
    unfold cost
    rw [← mul_pow, div_mul_div_cancel₀ (log_pos h₃).ne']
  linarith only [he, mul_le_mul_of_nonneg_left h₅ hc]

end Erdos432.Sift
end

/-! ## 32. Paying for a local exclusion -/

section
namespace Erdos432.Sift
open Finset Real

lemma local_gain {p w r s : ℕ} (hw : w < p) (hk : w ≤ r) (hs : 15*r*(r+1) ≤ s) :
    1 + 2*((w:ℝ)/p) ≤ (1 - (w:ℝ)/p) * (1+1/(5*(p:ℝ)))^s := by
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h₁ : (w:ℝ)+1 ≤ p := by exact_mod_cast hw
  have h₂ : (w:ℝ) ≤ r := by exact_mod_cast hk
  have h₃ : 15*(r:ℝ)*(r+1) ≤ s := by exact_mod_cast hs
  have h₄ : 0 ≤ 1 - (w:ℝ)/p := sub_nonneg.mpr ((div_le_one h₀).mpr (by linarith))
  have h₅ : (p:ℝ) ≤ ((r:ℝ)+1)*(p-w) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr (show (w:ℝ) ≤ p by linarith))]
  have h₆ : 15*(w:ℝ)*p ≤ (s:ℝ)*(p-w) := by
    calc
      _ ≤ 15*(r:ℝ)*p := by gcongr
      _ ≤ 15*(r:ℝ)*((r+1)*(p-w)) := by gcongr
      _ = 15*(r:ℝ)*(r+1)*(p-w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by linarith)
  have h₇ : 0 ≤ 1/(5*(p:ℝ)) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (one_add_mul_le_pow (a := 1/(5*(p:ℝ))) (by linarith) s) h₄)
  field_simp
  rw [div_le_div_iff₀ h₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₆ h₀.le]

lemma height_step {P : Finset ℕ} {p Z : ℕ} (hp : 2 ≤ p) (hz : p ≤ Z)
    (hq : ∀ q ∈ P, q.Prime ∧ q < p) :
    (1+1/(5*(p:ℝ))) * height P p ≤ height (insert p P) Z := by
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h₁ := height_ub P hp (fun q h => ⟨(hq q h).1, (hq q h).2.le⟩)
  have h₂ : 1/(5*(p:ℝ))*height P p ≤ log p / p := by
    rw [one_div, inv_mul_eq_div]
    rw [div_le_div_iff₀ (by positivity) h₀]
    linarith only [mul_le_mul_of_nonneg_right h₁ h₀.le]
  have h₃ : p ∉ P := fun h => (lt_irrefl p) (hq p h).2
  have h₄ := log_le_log h₀ (show (p:ℝ) ≤ Z by exact_mod_cast hz)
  rw [add_mul, one_mul]
  unfold height at *
  rw [sum_insert h₃]
  linarith

lemma gain {p w r s : ℕ} {l l' : ℝ}
    (hw : w < p) (hk : w ≤ r) (hs : 15*r*(r+1) ≤ s)
    (hl : 0 ≤ l) (h : (1+1/(5*(p:ℝ))) * l ≤ l') :
    (1+2*((w:ℝ)/p)) * l^s ≤ (1-(w:ℝ)/p) * l'^s := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hw' : 0 ≤ 1 - (w:ℝ)/p := sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hw.le))
  refine (mul_le_mul_of_nonneg_right (local_gain hw hk hs) (pow_nonneg hl s)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h s) hw'

end Erdos432.Sift
end

/-! ## 33. Fundamental estimate for arbitrary forbidden classes -/

section
namespace Erdos432.Sift
open Finset Real

def System (R : ℕ → Finset ℕ) (r Z : ℕ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ (R p).card < p ∧ (R p).card ≤ r ∧ ∀ b ∈ R p, b < p

variable {P : Finset ℕ} {R : ℕ → Finset ℕ} {r s Z N d a : ℕ}

lemma System.vol_pos (h : System R r Z P) : 0 < volume R P := by
  apply prod_pos
  intro p hp
  obtain ⟨hpr, _, hw, _⟩ := h p hp
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast hpr.pos : (0:ℝ) < p)).mpr
    (by exact_mod_cast hw))

theorem volume_lower (h : System R r Z P) (hz : 2 ≤ Z) (hs : 15*r*(r+1) ≤ s) :
    1 ≤ volume R P * height P Z ^ s := by
  induction P using induction_on_max generalizing Z with
  | h0 => simpa [volume] using one_le_pow₀ (height_lb ∅ hz) (n := s)
  | step p P hmax ih =>
    obtain ⟨hp, hle, hw, hk, _⟩ := h p (mem_insert_self ..)
    have hq : System R r p P := by
      intro q hq'
      obtain ⟨ht, _, hr⟩ := h q (mem_insert_of_mem hq')
      exact ⟨ht, (hmax q hq').le, hr⟩
    have h₁ := height_step hp.two_le hle (P := P)
      (fun q hq' => ⟨(hq q hq').1,hmax q hq'⟩)
    have hl : 0 ≤ height P p := le_trans zero_le_one (height_lb P hp.two_le)
    have h₂ := gain hw hk hs hl h₁
    have h₃ : height P p ^ s ≤ (1+2*(((R p).card:ℝ)/p))*height P p ^ s :=
      le_mul_of_one_le_left (by positivity) (by simp only [le_add_iff_nonneg_right]; positivity)
    refine (ih hq hp.two_le).trans ?_
    have hi : p ∉ P := fun he => (lt_irrefl p) (hmax p he)
    have he : volume R (insert p P) = volume R P * (1-((R p).card:ℝ)/p) := by
      rw [volume, prod_insert hi, mul_comm, volume]
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₃.trans h₂) hq.vol_pos.le

set_option maxHeartbeats 800000 in
/-- Both sides of a sieve with arbitrary local exclusions. -/
theorem fundamental (h : System R r Z P) (hz : 2 ≤ Z)
    (hs : 1 ≤ s) (hk : 15*r*(r+1) ≤ s) (hd : 0 < d)
    (hcop : ∀ q ∈ P, d.Coprime q) (hx : 1 < (N:ℝ)/d) :
    |(count N d a R P : ℝ) - (N:ℝ)/d * volume R P| ≤
      (N:ℝ)/d * volume R P * cost s (height P Z) ((N:ℝ)/d) := by
  induction P using induction_on_max generalizing Z d a with
  | h0 =>
    simp only [volume, prod_empty, mul_one]
    exact (count_empty N d a R hd).trans (cost_base hx (height_lb ∅ hz) hs)
  | step p P hmax ih =>
    obtain ⟨hp, hle, hw, hr, hb⟩ := h p (mem_insert_self ..)
    have hq : System R r p P := by
      intro q hq'
      obtain ⟨ht, _, hh⟩ := h q (mem_insert_of_mem hq')
      exact ⟨ht, (hmax q hq').le, hh⟩
    have hcop' : ∀ q ∈ P, d.Coprime q := fun q he => hcop q (mem_insert_of_mem he)
    have h₁ := height_step hp.two_le hle (P := P)
      (fun q hq' => ⟨(hq q hq').1,hmax q hq'⟩)
    let X : ℝ := N / (d:ℝ)
    let B := X * volume R P
    let z : ℝ := (R p).card / (p:ℝ)
    let C := cost s (height P p) X
    have hX : 0 < X := lt_trans zero_lt_one hx
    have hl : 0 ≤ height P p := le_trans zero_le_one (height_lb P hp.two_le)
    have hB : 0 < B := mul_pos hX hq.vol_pos
    have hlog : 0 < log X := log_pos hx
    have hgp : (1+2*z)*C ≤ (1-z)*cost s (height (insert p P) Z) X := by
      refine gain hw hr hk (by positivity : 0 ≤ 2*(s:ℝ)*height P p / log X) ?_
      rw [← mul_div_assoc, mul_left_comm]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hlog.le
    have hi : p ∉ P := fun he => (lt_irrefl p) (hmax p he)
    have hv : volume R (insert p P) = volume R P * (1-z) := by
      rw [volume, prod_insert hi, mul_comm]
      rfl
    rw [hv, ← mul_assoc, mul_assoc _ (1-z)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hgp hB.le)
    rw [mul_left_comm B (1+2*z)]
    have hc := ih (a := a) hq hp.two_le hd hcop' hx
    obtain ⟨f,hf⟩ := count_insert (P := P) (N := N) (a := a) (hcop p (mem_insert_self ..)) hb
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    by_cases hshort : log X ≤ 2*s*log p
    · have hZ : z ≤ 1 := (div_le_one (by linarith : (0:ℝ) < p)).mpr (by exact_mod_cast hw.le)
      have hL : log p ≤ height P p := by
        have ht (q : ℕ) (he : q ∈ P) : 0 ≤ log q / (q:ℝ) :=
          div_nonneg (by linarith [prime_log (hq q he).1.two_le]) (Nat.cast_nonneg _)
        unfold height
        linarith [sum_nonneg ht]
      have hm : count N d a R (insert p P) ≤ count N d a R P :=
        hf ▸ Nat.le_add_right _ _
      exact error_short hc (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) hB.le
        (cost_short hx (hshort.trans (mul_le_mul_of_nonneg_left hL (by positivity))))
        (by unfold z; positivity) hZ
    obtain ⟨hy,hy'⟩ := cost_dilate hx hl hs hp' (lt_of_not_ge hshort)
    have hdiv : (N:ℝ) / ((d*p:ℕ):ℝ) = X/p := by
      unfold X
      rw [Nat.cast_mul, div_div]
    have hcp (q : ℕ) (he : q ∈ P) : (d*p).Coprime q :=
      Nat.coprime_mul_iff_left.mpr ⟨hcop' q he, hp.coprime_iff_not_dvd.mpr
        (fun hu => (not_le.mpr (hmax q he)) (Nat.le_of_dvd (hq q he).1.pos hu))⟩
    refine error_long (R p) (fun i => count N (d*p) (f i) R P) hc (by simp only [← Nat.cast_sum, ← Nat.cast_add, hf]) ?_
    intro i _
    have hi' := ih (a := f i) hq hp.two_le (Nat.mul_pos hd hp.pos) hcp (hdiv ▸ hy)
    rw [hdiv, div_mul_eq_mul_div] at hi'
    refine hi'.trans ?_
    calc
      B/(p:ℝ) * cost s (height P p) (X/p) ≤ B/p * (2*C) :=
        mul_le_mul_of_nonneg_left hy' (by positivity)
      _ = 2 * (B*C)/p := by ring

end Erdos432.Sift
end

/-! ## 34. Effective upper and lower sieve -/

section
namespace Erdos432.Sift
open Finset Real
variable {P : Finset ℕ} {R : ℕ → Finset ℕ} {r s Z N : ℕ}

lemma cutoff (h : System R r Z P) (hz : 2 ≤ Z) (hs : 1 ≤ s) (hn : Z^(20*s) ≤ N) :
    1 < (N:ℝ) ∧ cost s (height P Z) N ≤ 1/2 := by
  have hz' : (1:ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
  have ht : (Z:ℝ)^(20*s) ≤ N := by exact_mod_cast hn
  have hn' : 1 < (N:ℝ) := lt_of_lt_of_le (one_lt_pow₀ hz' (by omega : 20*s ≠ 0)) ht
  have hp : 0 < log N := log_pos hn'
  have hl := log_le_log (by positivity) ht
  rw [log_pow, Nat.cast_mul, Nat.cast_ofNat] at hl
  have hlb : 0 ≤ height P Z := le_trans zero_le_one (height_lb P hz)
  have hub := height_ub P hz (fun p hh => ⟨(h p hh).1,(h p hh).2.1⟩)
  have hv : 2*(s:ℝ)*height P Z / log N ≤ 1/2 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hl, mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg (α := ℝ) s)]
  refine ⟨hn', (pow_le_pow_left₀ (by positivity) hv s).trans ?_⟩
  simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hs

theorem sift_range (h : System R r Z P) (hz : 2 ≤ Z) (hs : 1 ≤ s) (hk : 15*r*(r+1) ≤ s)
    (hn : Z^(20*s) ≤ N) :
    (N:ℝ) * volume R P / 2 ≤ count N 1 0 R P ∧
      (count N 1 0 R P : ℝ) ≤ 3/2 * N * volume R P := by
  obtain ⟨hn', hc⟩ := cutoff h hz hs hn
  have hu := fundamental (N := N) (a := 0) (d := 1) h hz hs hk (by decide)
    (fun _ _ => Nat.coprime_one_left _) (by simpa using hn')
  simp only [Nat.cast_one, div_one] at hu
  have hv := abs_le.mp (hu.trans (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (Nat.cast_nonneg _) h.vol_pos.le)))
  constructor <;> linarith

theorem sift_upper (h : System R r Z P) (hz : 2 ≤ Z) (hs : 1 ≤ s) (hk : 15*r*(r+1) ≤ s)
    (hn : Z^(20*s) ≤ N) : (count N 1 0 R P : ℝ) ≤ 2 * N * volume R P := by
  exact (sift_range h hz hs hk hn).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) h.vol_pos.le)

theorem sift_lower (h : System R r Z P) (hz : 2 ≤ Z) (hs : 1 ≤ s) (hk : 15*r*(r+1) ≤ s)
    (hn : Z^(20*s) ≤ N) : (N:ℝ)/(2*(5*log Z)^s) ≤ count N 1 0 R P := by
  refine le_trans ?_ (sift_range h hz hs hk hn).1
  have hl : 0 ≤ height P Z := le_trans zero_le_one (height_lb P hz)
  have huv := height_ub P hz (fun p hh => ⟨(h p hh).1,(h p hh).2.1⟩)
  have hv := (volume_lower h hz hk).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl huv s) h.vol_pos.le)
  have hz' : 0 < log Z := by linarith [prime_log hz]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) N)]

end Erdos432.Sift
end

/-! ## 35. Avoidance for an arbitrary finite prime set -/

section
/-!
# Avoiding additional large moduli

For p > Z the quotient and remainder of n < N encode it injectively
in a residue class and a quotient bounded by N/Z. Summing the losses over
a finite family of moduli suffices, even for arbitrary overlap.
-/

namespace Erdos432.Sift
open Finset

variable {N Z r s : ℕ} {A P Q : Finset ℕ} {R : ℕ → Finset ℕ}

/-- An arbitrary subset of the initial interval loses few elements under
a bounded number of extra residue constraints at large moduli. -/
theorem large_avoidance (hZ : 0 < Z) (hA : A ⊆ range N)
    (hQ : ∀ p ∈ Q, Z < p) (hR : ∀ p ∈ Q, (R p).card ≤ r) :
    A.card ≤ (A.filter (fun n => ∀ p ∈ Q, n % p ∉ R p)).card +
      Q.card*r*(N/Z+1) := by
  let good := A.filter (fun n => ∀ p ∈ Q, n % p ∉ R p)
  let bad := fun p => A.filter (fun n => n % p ∈ R p)
  have hb (p : ℕ) (hp : p ∈ Q) : (bad p).card ≤ r * (N/Z+1) := by
    have h : (bad p).card ≤ (R p ×ˢ range (N/Z+1)).card := by
      apply card_le_card_of_injOn (fun n => (n % p, n / p))
      · intro n hn
        obtain ⟨hn,hr⟩ := mem_filter.mp hn
        have hle : n / p ≤ N / Z := (Nat.div_le_div_right (mem_range.mp (hA hn)).le).trans
          (Nat.div_le_div_left (hQ p hp).le hZ)
        exact mem_product.mpr ⟨hr, mem_range.mpr (Nat.lt_succ_of_le hle)⟩
      · intro x _ y _ heq
        have hx := congrArg (fun v : ℕ × ℕ => v.1 + p*v.2) heq
        exact (Nat.mod_add_div x p).symm.trans (hx.trans (Nat.mod_add_div y p))
    rw [card_product, card_range] at h
    exact h.trans (Nat.mul_le_mul_right _ (hR p hp))
  have sub : A ⊆ good ∪ Q.biUnion bad := by
    intro n hn
    by_cases h : ∀ p ∈ Q, n % p ∉ R p
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · push_neg at h
      obtain ⟨p,hp,hr⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,hr⟩⟩)
  have hsum := sum_le_card_nsmul Q (fun p => (bad p).card) _ hb
  rw [smul_eq_mul, ← mul_assoc] at hsum
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans hsum) _))

/-- Enlarging the sifted family by Q. There is no disjointness assumption. -/
theorem count_union_large (N d a : ℕ) (P : Finset ℕ)
    (hZ : 0 < Z) (hQ : ∀ p ∈ Q, Z < p) (hR : ∀ p ∈ Q, (R p).card ≤ r) :
    count N d a R P ≤ count N d a R (P ∪ Q) + Q.card*r*(N/Z+1) := by
  let A := (range N).filter (fun n => n % d = a % d ∧ ∀ p ∈ P, n % p ∉ R p)
  have hA : A ⊆ range N := filter_subset _ _
  have he : (A.filter (fun n => ∀ p ∈ Q, n % p ∉ R p)).card =
      count N d a R (P ∪ Q) := by
    apply congrArg Finset.card
    ext n
    simp only [A, mem_filter, forall_mem_union, and_assoc]
  rw [← he]
  exact large_avoidance hZ hA hQ hR

private lemma real_loss_bound {M : ℝ} (hM : 0 < M) (hZ : 0 < Z)
    (hN : Z ≤ N) (hsmall : 8 * (Q.card : ℝ) * r * M ≤ Z) :
    ((Q.card*r*(N/Z+1) : ℕ) : ℝ) ≤ (N : ℝ) / (4*M) := by
  have hz : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hn : (Z : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hdiv : ((N/Z : ℕ) : ℝ) + 1 ≤ 2*((N : ℝ)/Z) := by
    rw [two_mul]
    exact add_le_add Nat.cast_div_le ((one_le_div hz).mpr hn)
  push_cast
  refine (mul_le_mul_of_nonneg_left hdiv (by positivity :
    0 ≤ (Q.card : ℝ) * r)).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < 4*M)]
  calc
    _ = (8 * (Q.card : ℝ) * r * M) * ((N : ℝ)/Z) := by ring
    _ ≤ (Z : ℝ) * ((N : ℝ)/Z) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = N := mul_div_cancel₀ _ hz.ne'

/-- If the large moduli consume at most half the given lower bound, at
least a quarter of N divided by the logarithmic factor still survives. -/
theorem count_union_large_lower (hZ : 2 ≤ Z) (hN : Z ≤ N)
    (hQ : ∀ p ∈ Q, Z < p) (hR : ∀ p ∈ Q, (R p).card ≤ r)
    (hlower : (N : ℝ) / (2*(5*Real.log Z)^s) ≤ count N 1 0 R P)
    (hsmall : 8 * (Q.card : ℝ) * r * (5*Real.log Z)^s ≤ Z) :
    (N : ℝ) / (4*(5*Real.log Z)^s) ≤ count N 1 0 R (P ∪ Q) := by
  have hz : 0 < Z := by omega
  have hm : 0 < (5*Real.log Z)^s := by
    have := Real.log_pos (by exact_mod_cast hZ : 1 < (Z : ℝ))
    positivity
  have hsum := Nat.cast_le (α := ℝ) |>.mpr (count_union_large N 1 0 P hz hQ hR)
  rw [Nat.cast_add] at hsum
  have hflip : (N : ℝ) / (2*(5*Real.log Z)^s) =
      2 * ((N : ℝ) / (4*(5*Real.log Z)^s)) := by ring
  linarith only [hflip, hlower, hsum, real_loss_bound hm hz hN hsmall]

open Filter

/-- For fixed r and s, a family with at most the square root of Z extra
moduli satisfies the loss condition uniformly for all sufficiently large Z. -/
theorem large_budget (r s : ℕ) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ Z : ℕ, T ≤ Z → ∀ q : ℕ, q^2 ≤ Z →
      8 * (q : ℝ) * r * (5*Real.log Z)^s ≤ Z := by
  let K := 8 * (r : ℝ) * 5^s
  have hk : 0 < K^2+1 := by positivity
  have hl : ∀ᶠ Z : ℕ in atTop,
      ‖Real.log Z ^ (s*2)‖ ≤ (1/(K^2+1)) * ‖(Z:ℝ)‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := s*2)).comp_tendsto tendsto_natCast_atTop_atTop
      |>.bound (one_div_pos.mpr hk)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hl.and (eventually_ge_atTop 2))
  refine ⟨T, (hT T le_rfl).2, ?_⟩
  intro Z hz q hq
  obtain ⟨h,_⟩ := hT Z hz
  have hq' : (q:ℝ)^2 ≤ Z := by exact_mod_cast hq
  rw [pow_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    one_div, inv_mul_eq_div, le_div_iff₀ hk] at h
  have h' : K^2 * (Real.log Z ^ s)^2 ≤ Z := by
    linarith only [h, sq_nonneg (Real.log Z ^ s)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg Z)
  calc
    _ = (q:ℝ)^2 * (K^2 * (Real.log Z ^ s)^2) := by
      dsimp only [K]
      rw [mul_pow (5:ℝ)]
      ring
    _ ≤ (Z:ℝ) * Z := mul_le_mul hq' h' (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Nat.cast_nonneg Z)
    _ = (Z:ℝ)^2 := (sq _).symm

/-- The small-prime sieve and the large-modulus union bound together.
The constants are independent of the prime values and of the forbidden sets. -/
theorem sift_large_lower (h : System R r Z P) (hz : 2 ≤ Z) (hs : 1 ≤ s)
    (hk : 15*r*(r+1) ≤ s) (hn : Z^(20*s) ≤ N)
    (hQ : ∀ p ∈ Q, Z < p) (hR : ∀ p ∈ Q, (R p).card ≤ r)
    (hsmall : 8 * (Q.card : ℝ) * r * (5*Real.log Z)^s ≤ Z) :
    (N : ℝ) / (4*(5*Real.log Z)^s) ≤ count N 1 0 R (P ∪ Q) :=
  count_union_large_lower hz ((Nat.le_self_pow (by omega : 20*s ≠ 0) Z).trans hn)
    hQ hR (sift_lower h hz hs hk hn) hsmall

/-- The size of the search interval can be taken polynomial in the number
of excluded primes, independently of how large the primes themselves are. -/
theorem polynomial_avoidance_lower (r s : ℕ) (hs : 1 ≤ s) (hk : 15*r*(r+1) ≤ s) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ (Z N : ℕ) (U : Finset ℕ) (R : ℕ → Finset ℕ),
      T ≤ Z → U.card^2 ≤ Z → Z^(20*s) ≤ N →
      (∀ p ∈ U, p.Prime ∧ (R p).card < p ∧ (R p).card ≤ r ∧ ∀ b ∈ R p, b < p) →
      (N : ℝ) / (4*(5*Real.log Z)^s) ≤ count N 1 0 R U := by
  obtain ⟨T,hT,hb⟩ := large_budget r s
  refine ⟨T,hT,?_⟩
  intro Z N U R hZ hu hn hv
  let P := U.filter (fun p => p ≤ Z)
  let Q := U.filter (fun p => ¬ p ≤ Z)
  have hP : System R r Z P := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact ⟨(hv p ha).1,hb,(hv p ha).2⟩
  have hQ : ∀ p ∈ Q, Z < p := fun _ hp => lt_of_not_ge (mem_filter.mp hp).2
  have hR : ∀ p ∈ Q, (R p).card ≤ r := fun _ hp => (hv _ (mem_filter.mp hp).1).2.2.1
  have hq : Q.card^2 ≤ Z :=
    (Nat.pow_le_pow_left (card_le_card (filter_subset _ U)) 2).trans hu
  have he : P ∪ Q = U := by
    ext p
    simp only [P, Q, mem_union, mem_filter, ← and_or_left, or_not, and_true]
  rw [← he]
  exact sift_large_lower hP (hT.trans hZ) hs hk hn hQ hR (hb Z hZ Q.card hq)

/-- One can also exclude a finite exceptional set of integers. For fixed r
the search bound is polynomial in the total number of primes and exceptions. -/
theorem polynomial_avoidance (r s : ℕ) (hs : 1 ≤ s) (hk : 15*r*(r+1) ≤ s) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ (U F : Finset ℕ) (R : ℕ → Finset ℕ),
      (∀ p ∈ U, p.Prime ∧ (R p).card < p ∧ (R p).card ≤ r ∧ ∀ b ∈ R p, b < p) →
      ∃ n : ℕ, n < (T + U.card + F.card)^(40*s) ∧ n ∉ F ∧ ∀ p ∈ U, n % p ∉ R p := by
  obtain ⟨T₁,h₁,hl⟩ := polynomial_avoidance_lower r s hs hk
  obtain ⟨T₂,h₂,hb⟩ := large_budget 1 s
  let T := max T₁ T₂
  have ht : T₁ ≤ T := le_max_left _ _
  have ht' : T₂ ≤ T := le_max_right _ _
  refine ⟨T,h₁.trans ht,?_⟩
  intro U F R hv
  let X := T + U.card + F.card
  let Z := X^2
  let N := X^(40*s)
  have hx : X ≤ Z := Nat.le_self_pow (by decide : 2 ≠ 0) X
  have htZ : T ≤ Z := (show T ≤ X by unfold X; omega).trans hx
  have hu : U.card^2 ≤ Z := Nat.pow_le_pow_left (by unfold X; omega : U.card ≤ X) _
  have hf : (F.card+1)^2 ≤ Z := Nat.pow_le_pow_left (by unfold X; omega : F.card+1 ≤ X) _
  have hn : Z^(20*s) = N := by
    unfold Z N
    rw [← pow_mul, show 2*(20*s) = 40*s by omega]
  have hz : Z ≤ N := (Nat.le_self_pow (by omega : 20*s ≠ 0) Z).trans_eq hn
  have hlog : 0 < Real.log Z :=
    Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hm := hb Z (ht'.trans htZ) _ hf
  push_cast at hm
  have hloss : (F.card:ℝ) < (N:ℝ) / (4*(5*Real.log Z)^s) := by
    apply (lt_div_iff₀ (by positivity : 0 < 4*(5*Real.log Z)^s)).mpr
    have hab : 4*(F.card:ℝ) < 8*((F.card:ℝ)+1) := by
      linarith [Nat.cast_nonneg (α := ℝ) F.card]
    have he := mul_lt_mul_of_pos_right hab (by positivity : 0 < (5*Real.log Z)^s)
    linarith only [he, hm, Nat.cast_le (α := ℝ) |>.mpr hz]
  have hcard : F.card < count N 1 0 R U := Nat.cast_lt (α := ℝ) |>.mp
    (hloss.trans_le (hl Z N U R (ht.trans htZ) hu hn.le hv))
  by_contra h
  apply not_le.mpr hcard
  apply card_le_card
  intro n hn'
  obtain ⟨hn',_,ha⟩ := mem_filter.mp hn'
  by_contra hnf
  exact h ⟨n, mem_range.mp hn', hnf, ha⟩

end Erdos432.Sift
end

/-! ## 36. Euler product from harmonic sums -/

section
/-!
# A finite Euler product bound from harmonic weights

At each stage, the multiples of p remaining in the sifted set map injectively
back into that set by division by p. Thus discarding them removes at most
a fraction 1/p of the remaining harmonic weight.
-/

namespace Erdos432.Sift

private def survivors (Z : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.range (Z+1)).filter (fun n => 0 < n ∧ ∀ p ∈ P, ¬ p ∣ n)

private theorem mem_survivors {Z n : ℕ} {P : Finset ℕ} :
    n ∈ survivors Z P ↔ n ≤ Z ∧ 0 < n ∧ ∀ p ∈ P, ¬ p ∣ n := by
  simp only [survivors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private theorem initial_weight (Z : ℕ) :
    Real.log ((Z : ℝ) + 1) ≤ ∑ n ∈ survivors Z ∅, (n : ℝ)⁻¹ := by
  induction Z with
  | zero =>
    simp [survivors]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  | succ Z ih =>
    have hs : survivors (Z+1) ∅ = insert (Z+1) (survivors Z ∅) := by
      ext n
      simp only [mem_survivors, Finset.mem_insert]
      simp
      omega
    have hn : Z+1 ∉ survivors Z ∅ := by simp [mem_survivors]
    have hp : 0 < (Z : ℝ) + 1 := by positivity
    have hq : 0 < (Z : ℝ) + 1 + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne', add_div, div_self hp.ne', one_div] at h
    rw [hs, Finset.sum_insert hn, Nat.cast_add, Nat.cast_one]
    linarith only [h, ih]

private theorem removed_weight (Z : ℕ) (P : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∑ n ∈ (survivors Z P).filter (fun n => p ∣ n), (n : ℝ)⁻¹ ≤
      (1 / (p : ℝ)) * ∑ n ∈ survivors Z P, (n : ℝ)⁻¹ := by
  let T := (survivors Z P).filter (fun n => p ∣ n)
  let g := fun n => n / p
  have sub : T.image g ⊆ survivors Z P := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hle,hpos,hfree⟩ := mem_survivors.mp hs
    exact mem_survivors.mpr ⟨(Nat.div_le_self n p).trans hle,
      Nat.div_pos (Nat.le_of_dvd hpos hd) hp,
      fun q hq h => hfree q hq (dvd_trans h (Nat.div_dvd_of_dvd hd))⟩
  have hinj : ∀ x ∈ T, ∀ y ∈ T, g x = g y → x = y := by
    intro x hx y hy h
    exact (Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2).symm.trans
      ((congrArg (p * ·) h).trans (Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2))
  calc
    _ = (1 / (p : ℝ)) * ∑ n ∈ T.image g, (n : ℝ)⁻¹ := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have h : p * g n = n := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      rw [one_div, ← mul_inv, ← Nat.cast_mul, h]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
      (by positivity)

private theorem survivor_weight (Z : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) * Real.log ((Z : ℝ) + 1) ≤
      ∑ n ∈ survivors Z P, (n : ℝ)⁻¹ := by
  induction P using Finset.induction_on with
  | empty => simpa using initial_weight Z
  | @insert p P hn ih =>
    obtain ⟨hp,hP⟩ := (Finset.forall_mem_insert _ _ _).mp hP
    have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp
    have h0 : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr (div_le_self zero_le_one h1)
    have hs : survivors Z (insert p P) = (survivors Z P).filter (fun n => ¬ p ∣ n) := by
      ext n
      simp only [mem_survivors, Finset.mem_filter, Finset.forall_mem_insert]
      exact ⟨fun ⟨hx,hy,hp,hr⟩ => ⟨⟨hx,hy,hr⟩,hp⟩,
        fun ⟨⟨hx,hy,hr⟩,hp⟩ => ⟨hx,hy,hp,hr⟩⟩
    rw [Finset.prod_insert hn, mul_assoc, hs]
    refine (mul_le_mul_of_nonneg_left (ih hP) h0).trans ?_
    have htotal := Finset.sum_filter_add_sum_filter_not (survivors Z P)
      (fun n => p ∣ n) (fun n => (n : ℝ)⁻¹)
    rw [sub_mul, one_mul]
    linarith only [htotal, removed_weight Z P p hp]

theorem euler_bound_succ (Z : ℕ) (hZ : 1 ≤ Z) :
    (∏ p ∈ (Finset.range (Z+1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      1 / Real.log ((Z : ℝ) + 1) := by
  let P := (Finset.range (Z+1)).filter Nat.Prime
  have hP : ∀ p ∈ P, 0 < p := fun _ hp => (Finset.mem_filter.mp hp).2.pos
  have sub : survivors Z P ⊆ {1} := by
    intro n hn
    obtain ⟨hle,hpos,hfree⟩ := mem_survivors.mp hn
    apply Finset.mem_singleton.mpr
    by_contra hne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    exact hfree p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd hpos hd).trans hle)), hp⟩) hd
  have hpos : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  apply (le_div_iff₀ (Real.log_pos (by linarith : 1 < (Z : ℝ) + 1))).mpr
  refine (survivor_weight Z P hP).trans ?_
  calc
    _ ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = 1 := by simp

theorem euler_bound (Z : ℕ) (hZ : 2 ≤ Z) :
    (∏ p ∈ (Finset.range (Z+1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      1 / Real.log Z := by
  have h : 1 < (Z : ℝ) := by exact_mod_cast hZ
  exact (euler_bound_succ Z (by omega)).trans
    (one_div_le_one_div_of_le (Real.log_pos h)
      (Real.log_le_log (zero_lt_one.trans h) (le_add_of_nonneg_right zero_le_one)))

end Erdos432.Sift
end

/-! ## 37. Local exclusions for fixed shifts -/

section
/-!
Fixed shifts and sieving in a coprime sumset. Only one element can occupy
a forbidden class, even if the prime touches several different classes.
-/

namespace Erdos432.Sift
open Finset

/-- Forbidden residues of the first summand modulo p, in [0,p) for p positive. -/
def negShifts (H : Finset ℕ) (p : ℕ) : Finset ℕ :=
  H.image (fun b : ℕ => (-(b : ZMod p)).val)

variable {A B : Set ℕ} {H P : Finset ℕ} {p Z : ℕ}

theorem negShifts_lt (hp : 0 < p) (b : ℕ) (hb : b ∈ negShifts H p) : b < p := by
  letI : NeZero p := ⟨hp.ne'⟩
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  exact ZMod.val_lt _

theorem negShifts_card (hH : ∀ y ∈ H, y < p) : (negShifts H p).card = H.card := by
  apply card_image_of_injOn
  intro y hy z hz e
  have h₁ := hH y hy
  have h₂ := hH z hz
  letI : NeZero p := ⟨by omega⟩
  have he : (y : ZMod p) = (z : ZMod p) := neg_injective ((ZMod.val_injective p) e)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at he
  exact he

theorem negShifts_volume (hp : ∀ p ∈ P, p.Prime)
    (hH : ∀ p ∈ P, ∀ y ∈ H, y < p) (hk : ∀ p ∈ P, H.card < p) :
    (∏ p ∈ P, (1 - ((negShifts H p).card:ℝ)/p)) ≤
      (∏ p ∈ P, (1-1/(p:ℝ)))^H.card := by
  rw [← prod_pow]
  apply prod_le_prod
  · intro p h
    rw [negShifts_card (hH p h)]
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast (hp p h).pos)).mpr
      (by exact_mod_cast (hk p h).le))
  · intro p h
    have h₁ : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).pos
    have h₂ : (1:ℝ)/p ≤ 1 := (div_le_one (by linarith only [h₁])).mpr h₁
    have hb := one_add_mul_le_pow (show -2 ≤ -(1/(p:ℝ)) by linarith only [h₂]) H.card
    rw [negShifts_card (hH p h), sub_eq_add_neg 1 (1/(p:ℝ))]
    exact le_trans (le_of_eq (by ring)) hb

theorem mem_negShifts (hp : 0 < p) (n : ℕ) :
    n % p ∈ negShifts H p ↔ ∃ b ∈ H, (n : ZMod p) = -(b : ZMod p) := by
  letI : NeZero p := ⟨hp.ne'⟩
  rw [negShifts, mem_image, ← ZMod.val_natCast]
  constructor
  · rintro ⟨y,hy,e⟩
    exact ⟨y,hy, ZMod.val_injective p e.symm⟩
  · rintro ⟨y,hy,e⟩
    exact ⟨y,hy,congrArg ZMod.val e.symm⟩

/-- Apply condition (C) to the actual set of shifts H. The primes need not
separate H, so even the bound with the true class counts holds. -/
theorem shift_count_classes (N : ℕ) (hH : (H : Set ℕ) ⊆ B) (hp : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, Leak.ConditionC A B (fun a : ℕ => (a : ZMod p))
      (fun b : ℕ => -(b : ZMod p))) :
    (A ∩ (range N : Set ℕ)).ncard ≤
      count N 1 0 (negShifts H) P + ∑ p ∈ P, (negShifts H p).card := by
  classical
  let E := (range N).filter (fun a => a ∈ A)
  let bad := fun p => E.filter fun n => n % p ∈ negShifts H p
  let V := (range N).filter fun n =>
    n % 1 = 0 % 1 ∧ ∀ p ∈ P, n % p ∉ negShifts H p
  have he : (A ∩ (range N : Set ℕ)) = (E : Set ℕ) := by
    ext n
    simp [E, and_comm]
  have hb (p : ℕ) (h : p ∈ P) : (bad p).card ≤ (negShifts H p).card := by
    apply card_le_card_of_injOn (fun n => n % p) (fun _ hn => (mem_filter.mp hn).2)
    intro x hx y hy e
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    obtain ⟨b,hb,eq⟩ := (mem_negShifts (hp p h).pos x).mp hb
    have hxy : (x : ZMod p) = (y : ZMod p) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr e
    exact (hc p h).1 (mem_filter.mp hx).2 (mem_filter.mp (mem_filter.mp hy).1).2
      (hH hb) eq (hxy.symm.trans eq)
  have hu : E ⊆ V ∪ P.biUnion bad := by
    intro n hn
    by_cases h : ∀ p ∈ P, n % p ∉ negShifts H p
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hn).1,by simp [Nat.mod_one],h⟩)
    · push_neg at h
      obtain ⟨p,hp,hh⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,hh⟩⟩)
  rw [he, Set.ncard_coe_Finset]
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum hb)) _))

theorem shift_count (N : ℕ) (hH : (H : Set ℕ) ⊆ B) (hp : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, Leak.ConditionC A B (fun a : ℕ => (a : ZMod p))
      (fun b : ℕ => -(b : ZMod p))) :
    (A ∩ (range N : Set ℕ)).ncard ≤ count N 1 0 (negShifts H) P + H.card * P.card := by
  refine (shift_count_classes N hH hp hc).trans (Nat.add_le_add_left ?_ _)
  have hs := sum_le_card_nsmul P (fun p => (negShifts H p).card) H.card
    (fun p _ => card_image_le)
  rw [smul_eq_mul, mul_comm] at hs
  exact hs

theorem shift_count_valid (N : ℕ) (v : Valid A B) (hH : (H : Set ℕ) ⊆ B)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Z) :
    (A ∩ (range N : Set ℕ)).ncard ≤ count N 1 0 (negShifts H) P + H.card * Z := by
  have hs : P ⊆ Leak.small Z := fun p h => Leak.mem_small.mpr (hp p h)
  exact (shift_count N hH (fun p h => (hp p h).1)
    (fun p h => Leak.conditionC v.2.2 (hp p h).1)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((card_le_card hs).trans (Leak.small_card Z))) _)

end Erdos432.Sift
end

/-! ## 38. Euler product above the fixed shifts -/

section
/-!
# Sieve volume for a fixed finite set of shifts

We discard the primes up to a fixed threshold T. For larger primes the
shifts give distinct forbidden classes. The finite product lost at T
contributes only a constant depending on the shifts.
-/

namespace Erdos432.Sift
open Finset

theorem tail_volume (H : Finset ℕ) :
    ∃ (C : ℝ) (T : ℕ), 0 < C ∧ 2 ≤ T ∧ ∀ Z : ℕ, T ≤ Z → ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ H.card < p ∧ ∀ y ∈ H, y < p) ∧
      volume (negShifts H) P ≤ C / (Real.log Z)^H.card := by
  let T := max 2 (max H.card (H.sup id))
  let Q := fun z : ℕ => (range (z+1)).filter Nat.Prime
  let f := fun p : ℕ => 1 - 1 / (p : ℝ)
  let D := ∏ p ∈ Q T, f p
  have mem (p z : ℕ) : p ∈ Q z ↔ p ≤ z ∧ p.Prime := by
    simp only [Q, mem_filter, mem_range, Nat.lt_succ_iff]
  have pos (p : ℕ) (hp : p.Prime) : 0 < f p := by
    have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)
  have hD : 0 < D := prod_pos (fun p h => pos p ((mem p T).mp h).2)
  have hT : 2 ≤ T := le_max_left _ _
  refine ⟨(1 / D)^H.card, T, pow_pos (one_div_pos.mpr hD) _, hT, ?_⟩
  intro Z hZ
  let P := Q Z \ Q T
  have sub : Q T ⊆ Q Z := by
    intro p h
    obtain ⟨hle,hp⟩ := (mem p T).mp h
    exact (mem p Z).mpr ⟨hle.trans hZ,hp⟩
  have good (p : ℕ) (h : p ∈ P) :
      p.Prime ∧ p ≤ Z ∧ H.card < p ∧ ∀ y ∈ H, y < p := by
    obtain ⟨hz,ht⟩ := mem_sdiff.mp h
    obtain ⟨hle,hp⟩ := (mem p Z).mp hz
    have hlt : T < p := lt_of_not_ge (fun h => ht ((mem p T).mpr ⟨h,hp⟩))
    have hmax : max H.card (H.sup id) < p := lt_of_le_of_lt (le_max_right _ _) hlt
    refine ⟨hp, hle, (max_lt_iff.mp hmax).1, ?_⟩
    intro y hy
    exact lt_of_le_of_lt (le_sup (f := id) hy) (max_lt_iff.mp hmax).2
  have hp (p : ℕ) (h : p ∈ P) := (good p h).1
  have bound : (∏ p ∈ P, f p) ≤ 1 / D / Real.log Z := by
    rw [div_right_comm]
    apply (le_div_iff₀ hD).mpr
    exact (prod_sdiff (f := f) sub).le.trans (euler_bound Z (hT.trans hZ))
  refine ⟨P, good, (negShifts_volume hp (fun p h => (good p h).2.2.2)
    (fun p h => (good p h).2.2.1)).trans ?_⟩
  rw [← div_pow]
  exact pow_le_pow_left₀ (prod_nonneg (fun p h => (pos p (hp p h)).le)) bound _

end Erdos432.Sift
end

/-! ## 39. From a power cutoff to logarithmic savings -/

section
/-!
Converting a finite estimate with a free cutoff into a logarithmic saving.
An integer D-th root makes the logarithms comparable and absorbs an additive
error linear in the cutoff.
-/

namespace Erdos432.Sift
open Filter Asymptotics

private theorem cutoff_exists (T D n : ℕ) (hd : 2 ≤ D) (hn : (T+2)^D ≤ n) :
    ∃ Z : ℕ, T ≤ Z ∧ 2 ≤ Z ∧ Z^D ≤ n ∧ n ≤ (Z^2)^D := by
  let P := fun z : ℕ => z^D ≤ n
  let Z := Nat.findGreatest P n
  have hd' : D ≠ 0 := by omega
  have ht := (Nat.le_self_pow hd' (T+2)).trans hn
  have h₁ : T+2 ≤ Z := Nat.le_findGreatest (P := P) ht hn
  have h₂ : Z^D ≤ n := Nat.findGreatest_spec (P := P) ht hn
  have h₃ : n < (Z+1)^D := by
    by_contra! hf
    exact (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self Z)
      ((Nat.le_self_pow hd' (Z+1)).trans hf)) hf
  have h₄ : Z+1 ≤ Z^2 := by nlinarith only [h₁, Nat.zero_le T]
  exact ⟨Z,by omega,by omega,h₂,h₃.le.trans (Nat.pow_le_pow_left h₄ D)⟩

/-- The finite estimate with exponent k gives a big-O bound at the same exponent. -/
theorem log_bigO (f : ℕ → ℝ) (k : ℕ) (hn : ∀ n, 0 ≤ f n)
    (h : ∃ (C : ℝ) (D T : ℕ), 0 < C ∧ 2 ≤ D ∧ ∀ (n Z : ℕ),
      T ≤ Z → Z^D ≤ n → f n ≤ C * n / (Real.log Z)^k + C * Z) :
    f =O[atTop] (fun n : ℕ => (n:ℝ) / (Real.log n)^k) := by
  obtain ⟨C,D,T,hC,hD,hf⟩ := h
  let K := (D:ℝ)*2
  apply IsBigO.of_bound (C*K^k + C)
  have hl : ∀ᶠ n : ℕ in atTop, ‖Real.log n ^ (k*2)‖ ≤ 1 * ‖(n:ℝ)‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := k*2)).comp_tendsto tendsto_natCast_atTop_atTop
      |>.bound zero_lt_one
  filter_upwards [eventually_ge_atTop ((T+2)^D), eventually_ge_atTop 2, hl] with n ht h₂ hl'
  obtain ⟨Z,hZ,h₂Z,hz,hz'⟩ := cutoff_exists T D n hD ht
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hZ' : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlog : Real.log n ≤ K * Real.log Z := by
    have hh : (n:ℝ) ≤ ((Z:ℝ)^2)^D := by exact_mod_cast hz'
    have hx := Real.log_le_log hp hh
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, ← mul_assoc] at hx
    exact hx
  have hmain : C * n / (Real.log Z)^k ≤ C * K^k * ((n:ℝ) / (Real.log n)^k) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hZ' _) (pow_pos hn' _)]
    have hh := pow_le_pow_left₀ hn'.le hlog k
    rw [mul_pow] at hh
    exact (mul_le_mul_of_nonneg_left hh (mul_pos hC hp).le).trans_eq (by ring)
  have herr : (Z:ℝ) ≤ (n:ℝ) / (Real.log n)^k := by
    rw [le_div_iff₀ (pow_pos hn' _)]
    rw [Real.norm_of_nonneg (pow_nonneg hn'.le _), Real.norm_of_nonneg hp.le,
      one_mul, pow_mul] at hl'
    have hs : (Z:ℝ)^2 ≤ n := by
      exact_mod_cast (Nat.pow_le_pow_right (show 0 < Z by omega) hD).trans hz
    exact le_of_sq_le_sq (by rw [mul_pow, sq (n:ℝ)]; exact mul_le_mul hs hl' (sq_nonneg _) hp.le)
      hp.le
  rw [Real.norm_of_nonneg (hn n), Real.norm_of_nonneg (div_pos hp (pow_pos hn' _)).le,
    add_mul]
  exact (hf n Z hZ hz).trans (add_le_add hmain (mul_le_mul_of_nonneg_left herr hC.le))

/-- One additional logarithmic power turns the uniform estimate into little-o. -/
theorem log_saving (f : ℕ → ℝ) (k : ℕ) (hn : ∀ n, 0 ≤ f n)
    (h : ∃ (C : ℝ) (D T : ℕ), 0 < C ∧ 2 ≤ D ∧ ∀ (n Z : ℕ),
      T ≤ Z → Z^D ≤ n → f n ≤ C * n / (Real.log Z)^(k+1) + C * Z) :
    f =o[Filter.atTop] (fun n : ℕ => (n:ℝ) / (Real.log n)^k) := by
  refine (log_bigO f (k+1) hn h).trans_isLittleO (isLittleO_iff.mpr ?_)
  intro c hc
  have ht : ∀ᶠ n : ℕ in atTop, 1/c ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1/c))
  filter_upwards [ht] with n hlog
  have hp := (div_pos zero_lt_one hc).trans_le hlog
  have hu : 0 ≤ (n:ℝ) / (Real.log n)^k := by positivity
  rw [pow_succ, div_mul_eq_div_div, Real.norm_of_nonneg (div_nonneg hu hp.le),
    Real.norm_of_nonneg hu,div_le_iff₀ hp,mul_right_comm]
  exact le_mul_of_one_le_left hu (by simpa [mul_comm] using (div_le_iff₀ hc).mp hlog)

end Erdos432.Sift
end

/-! ## 40. Unconditional bounds on the two summands -/

section
/-!
One summand is thinner than every fixed logarithmic scale once the opposite
summand is infinite. A polylogarithmic bound for the smaller side suffices
to transfer that saving to the sumset, even when the smaller side changes.
-/

namespace Erdos432.Sift
open Finset Filter Asymptotics Truncation
open scoped Pointwise

/-- The number of members of A in the closed interval [0,n]. -/
noncomputable def side (A : Set ℕ) (n : ℕ) : ℝ := (cut A n).card

theorem side_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ side A n := Nat.cast_nonneg _

theorem side_eq_ncard (A : Set ℕ) (n : ℕ) :
    side A n = ((A ∩ (range (n+1) : Set ℕ)).ncard : ℝ) := by
  have hu : (cut A n : Set ℕ) = A ∩ (range (n+1) : Set ℕ) := by
    ext a
    simp only [mem_coe, mem_cut, Set.mem_inter_iff, mem_range, Nat.lt_succ_iff]
  rw [← hu, Set.ncard_coe_Finset, side]

/-- All constants are chosen from H before the summands or cutoffs. -/
theorem fixed_shifts (H : Finset ℕ) :
    ∃ (C : ℝ) (D T : ℕ), 0 < C ∧ 2 ≤ D ∧
      ∀ (A B : Set ℕ), (H : Set ℕ) ⊆ B →
      (∀ p : ℕ, p.Prime → Leak.ConditionC A B (fun a : ℕ => (a : ZMod p))
        (fun b : ℕ => -(b : ZMod p))) →
      ∀ (n Z : ℕ), T ≤ Z → Z^D ≤ n →
        side A n ≤ C * n / (Real.log Z)^H.card + C * Z := by
  obtain ⟨C,T,hC,hT,hv⟩ := tail_volume H
  let s := 15*H.card*(H.card+1) + 1
  have hs : 1 ≤ s := Nat.succ_pos _
  have hs' : 15*H.card*(H.card+1) ≤ s := Nat.le_succ _
  refine ⟨4*C + H.card,20*s,T,by positivity,by omega,?_⟩
  intro A B hH hc n Z hZ hn
  obtain ⟨P,hp,hvol⟩ := hv Z hZ
  have hz := hT.trans hZ
  have ht : System (negShifts H) H.card Z P := by
    intro p h
    obtain ⟨hpr,hle,hk,hy⟩ := hp p h
    rw [negShifts_card hy]
    exact ⟨hpr,hle,hk,le_rfl,negShifts_lt hpr.pos⟩
  have hu := sift_upper ht hz hs hs' (hn.trans (Nat.le_succ n))
  have hcount := shift_count (n+1) hH (fun p h => (hp p h).1)
    (fun p h => hc p (hp p h).1)
  have hP : P ⊆ Leak.small Z := fun p h => Leak.mem_small.mpr ⟨(hp p h).1,(hp p h).2.1⟩
  have hP' := (card_le_card hP).trans (Leak.small_card Z)
  have he : side A n ≤ (count (n+1) 1 0 (negShifts H) P : ℝ) + (H.card:ℝ)*Z := by
    rw [side_eq_ncard]
    exact_mod_cast hcount.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hP') _)
  have hn' : (1:ℝ) ≤ n := by
    exact_mod_cast (Nat.one_le_pow (20*s) Z (by omega)).trans hn
  have hz' : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  refine he.trans (add_le_add (hu.trans ?_) ?_)
  · refine (mul_le_mul_of_nonneg_left hvol (by positivity : (0:ℝ) ≤ 2*((n+1 : ℕ):ℝ))).trans ?_
    rw [← mul_div_assoc,Nat.cast_add,Nat.cast_one]
    apply div_le_div_of_nonneg_right _ (pow_pos hz' _).le
    linarith only [mul_le_mul_of_nonneg_left hn' hC.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) H.card) (Nat.cast_nonneg (α := ℝ) n)]
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)

/-- The first side may be finite. Only the opposite side needs to be infinite. -/
theorem single_side {A B : Set ℕ} (hb : B.Infinite)
    (hc : ∀ p : ℕ, p.Prime → Leak.ConditionC A B (fun a : ℕ => (a : ZMod p))
      (fun b : ℕ => -(b : ZMod p))) (k : ℕ) :
    side A =o[atTop] gauge k := by
  obtain ⟨H,hH,hk⟩ := hb.exists_subset_card_eq (k+1)
  obtain ⟨C,D,T,hC,hD,h⟩ := fixed_shifts H
  apply log_saving (side A) k (side_nonneg A)
  refine ⟨C,D,T,hC,hD,?_⟩
  rw [← hk]
  exact h A B hH hc

theorem single_left {A B : Set ℕ} (v : Valid A B) (k : ℕ) :
    side A =o[atTop] gauge k :=
  single_side v.2.1 (fun _ hp => Leak.conditionC v.2.2 hp) k

theorem single_right {A B : Set ℕ} (v : Valid A B) (k : ℕ) :
    side B =o[atTop] gauge k :=
  single_left (A := B) (B := A) ⟨v.2.1,v.1,by rw [add_comm]; exact v.2.2⟩ k


/-- The side of polylogarithmic size can depend on n. -/
theorem product_if_polylog_min {A B : Set ℕ} (v : Valid A B) {k : ℕ}
    (h : (fun n => min (side A n) (side B n)) =O[atTop] (fun n : ℕ => (Real.log n)^k))
    (m : ℕ) :
    (fun n => side A n * side B n) =o[atTop] gauge m := by
  have hs := (single_left v (m+k)).add (single_right v (m+k))
  have hmax : (fun n => max (side A n) (side B n)) =o[atTop] gauge (m+k) := by
    refine IsBigO.trans_isLittleO (isBigO_of_le _ ?_) hs
    intro n
    have ha := side_nonneg A n
    have hb := side_nonneg B n
    rw [Real.norm_of_nonneg (le_max_of_le_left ha), Real.norm_of_nonneg (add_nonneg ha hb)]
    exact max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
  refine (hmax.mul_isBigO h).congr' ?_ ?_
  · exact Eventually.of_forall fun n => (mul_comm _ _).trans (min_mul_max _ _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [gauge,gauge,pow_add,div_mul_eq_div_div,div_mul_cancel₀ _ (pow_pos hl k).ne']

theorem growth_if_polylog_min {A B : Set ℕ} (v : Valid A B) {k : ℕ}
    (h : (fun n => min (side A n) (side B n)) =O[atTop] (fun n : ℕ => (Real.log n)^k))
    (m : ℕ) :
    growth A B =o[atTop] gauge m := by
  refine IsBigO.trans_isLittleO (isBigO_of_le _ ?_) (product_if_polylog_min v h m)
  intro n
  rw [Real.norm_of_nonneg (show 0 ≤ growth A B n from Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (side_nonneg A n) (side_nonneg B n))]
  exact growth_le_product A B n

theorem growth_if_polylog {A B : Set ℕ} (v : Valid A B) {k : ℕ}
    (h : side B =O[atTop] (fun n : ℕ => (Real.log n)^k)) (m : ℕ) :
    growth A B =o[atTop] gauge m := by
  apply growth_if_polylog_min v (k := k) _ m
  refine (isBigO_of_le _ ?_).trans h
  intro n
  rw [Real.norm_of_nonneg (le_min (side_nonneg A n) (side_nonneg B n)),
    Real.norm_of_nonneg (side_nonneg B n)]
  exact min_le_right _ _

/-- At every sufficiently large cutoff where the product reaches a fixed
logarithmic scale, *both* sides exceed any prescribed fixed logarithmic power.
There is no restriction on how often such cutoffs exist. -/
theorem large_product_forces_large_sides {A B : Set ℕ} (v : Valid A B)
    (m k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, gauge m n ≤ side A n * side B n →
      C * (Real.log n)^k < min (side A n) (side B n) := by
  have hs := (single_left v (m+k)).add (single_right v (m+k))
  have hc : (fun n : ℕ => C * (Real.log n)^k) =O[atTop] (fun n : ℕ => (Real.log n)^k) := by
    apply IsBigO.of_bound ‖C‖
    exact Eventually.of_forall fun n => (norm_mul _ _).le
  have hsmall : (fun n : ℕ => (side A n + side B n) * (C * (Real.log n)^k)) =o[atTop] gauge m := by
    refine (hs.mul_isBigO hc).congr' (EventuallyEq.rfl) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [gauge,gauge,pow_add,div_mul_eq_div_div,div_mul_cancel₀ _ (pow_pos hl k).ne']
  filter_upwards [hsmall.bound (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop 2] with n h hn
  intro hh
  have hpos : 0 < gauge m n := div_pos (by exact_mod_cast (show 0 < n by omega))
    (pow_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) _)
  rw [Real.norm_of_nonneg hpos.le] at h
  by_contra! hmin
  have ha := side_nonneg A n
  have hb := side_nonneg B n
  have hx : max (side A n) (side B n) ≤ side A n + side B n :=
    max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
  have hu := mul_le_mul hx hmin (le_min ha hb) (add_nonneg ha hb)
  rw [mul_comm (max _ _), min_mul_max] at hu
  have hv := (hh.trans hu).trans ((le_abs_self _).trans h)
  linarith only [hv,hpos]

theorem dense_cutoffs_force_large_sides {A B : Set ℕ} (v : Valid A B)
    (m k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, gauge m n ≤ growth A B n →
      C * (Real.log n)^k < min (side A n) (side B n) :=
  (large_product_forces_large_sides v m k C).mono fun n h h' =>
    h (h'.trans (growth_le_product A B n))

end Erdos432.Sift
end

/-! ## 41. Thinning and sharpness for sparse columns under L1 -/

section
/-!
Thinning with one retained column and the resulting classification of
universal bounds when one side has a prescribed polylogarithmic cap.
There is no monotonicity assumption on the cap. Only the lower sieve
input is used in the converse direction.
-/

namespace Erdos432.Sift
open Finset Filter Asymptotics Truncation
open scoped Pointwise

/-- Keep a specified point of an infinite subset of the natural numbers while
making its counting function eventually smaller than any divergent cap. -/
theorem thin_set {B : Set ℕ} (hi : B.Infinite) {b : ℕ} (hb : b ∈ B)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ T ⊆ B, T.Infinite ∧ b ∈ T ∧ ∀ᶠ n in atTop, side T n ≤ g n := by
  have pick (k : ℕ) : ∃ x ∈ B, k < x ∧ ∀ n ≥ x, ((k+2 : ℕ) : ℝ) ≤ g n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hg ((k+2 : ℕ) : ℝ))
    obtain ⟨x,hx,hu⟩ := hi.exists_gt (max N k)
    exact ⟨x,hx,(le_max_right _ _).trans_lt hu,fun n hn =>
      hN n (((le_max_left _ _).trans hu.le).trans hn)⟩
  choose f hf hf' hstep using pick
  let T := insert b (Set.range f)
  refine ⟨T,?_,?_,Set.mem_insert _ _,?_⟩
  · rintro x (rfl|⟨i,rfl⟩)
    · exact hb
    · exact hf i
  · exact Set.infinite_of_forall_exists_gt fun k =>
      ⟨f k,Set.mem_insert_of_mem b ⟨k,rfl⟩,hf' k⟩
  filter_upwards [tendsto_atTop.mp hg 1] with n hn
  let U := (range (n+1)).filter fun k => f k ≤ n
  have hsub : cut T n ⊆ insert b (U.image f) := by
    intro x hx
    obtain ⟨hx,hxn⟩ := mem_cut.mp hx
    rcases hx with hx|⟨k,rfl⟩
    · exact mem_insert.mpr (Or.inl hx)
    · have hk := hf' k
      exact mem_insert_of_mem (mem_image.mpr ⟨k,mem_filter.mpr
        ⟨mem_range.mpr (by omega),hxn⟩,rfl⟩)
  have hc : (cut T n).card ≤ U.card + 1 :=
    (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  by_cases hu : U.Nonempty
  · let k := U.max' hu
    have hk : U ⊆ range (k+1) := fun i h => mem_range.mpr
      (Nat.lt_succ_of_le (U.le_max' i h))
    have hl : U.card ≤ k+1 := (card_le_card hk).trans_eq (card_range _)
    refine le_trans (Nat.cast_le.mpr ?_) (hstep k n (mem_filter.mp (U.max'_mem hu)).2)
    exact hc.trans (Nat.add_le_add_right hl 1)
  · rw [not_nonempty_iff_eq_empty.mp hu,card_empty] at hc
    exact (show side T n ≤ 1 by unfold side; exact_mod_cast hc).trans hn

/-- A retained positive column supplies distinct positive sum values. -/
theorem column_le_growth (A : Set ℕ) {B : Set ℕ} {b : ℕ} (hb : b ∈ B) (hb' : 0 < b)
    (n : ℕ) : (primeColumnCounting A b n : ℝ) ≤ growth A B n := by
  let U := {a | a ∈ A ∧ Nat.Prime (a+b) ∧ a+b ≤ n}
  have hU : U.Finite := (Set.finite_Iic n).subset fun a ha =>
    (Nat.le_add_right a b).trans ha.2.2
  have hu : (hU.toFinset : Set ℕ) ⊆ A := fun _ h => (hU.mem_toFinset.mp h).1
  have hs := Table.count_rows hU.toFinset hu hb hb' (fun _ h => (hU.mem_toFinset.mp h).2.2)
  rw [← Set.ncard_eq_toFinset_card U hU] at hs
  exact Nat.cast_le.mpr hs

/-- The fixed column supporting the lower bound survives arbitrary thinning
of the other columns. This works for all divergent g. -/
theorem exceed_thin (L : L1Sieve) (g : ℕ → ℝ) (hg : Tendsto g atTop atTop)
    (h : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < h n) (hu : ¬ Controlled h) :
    ∃ A B : Set ℕ, Valid A B ∧ (∀ᶠ n in atTop, side B n ≤ g n) ∧
      ∀ C : ℝ, ∃ᶠ n in atTop, C*h n < growth A B n := by
  obtain ⟨A,B,b,v,hb,hb',_,hbig⟩ := exceed_prime_column (to_patterns (from_l1 L)) h hp hu
  obtain ⟨T,hsub,hi,hbt,ht⟩ := thin_set v.2.1 hb g hg
  have v' : Valid A T :=
    ⟨v.1,hi,v.2.2.mono (Set.add_subset_add (Set.Subset.rfl) hsub)⟩
  exact ⟨A,T,v',ht,fun C => (hbig C).mono fun n hn =>
    hn.trans_le (column_le_growth A hbt hb' n)⟩

/-- Forward implication with no analytic hypotheses. -/
theorem thin_upper {g h : ℕ → ℝ} {k : ℕ}
    (hk : g =O[atTop] (fun n : ℕ => (Real.log n)^k)) (hh : Controlled h)
    (A B : Set ℕ) (v : Valid A B) (hb : ∀ᶠ n in atTop, side B n ≤ g n) :
    growth A B =o[atTop] h := by
  obtain ⟨m,hm⟩ := hh
  have hs := (norm_comp (side_nonneg B) hb).trans hk
  exact (growth_if_polylog v hs m).trans_isBigO hm

/-- Any universal bound for pairs with an arbitrarily slowly growing cap
on the second side must dominate a fixed logarithmic scale. -/
theorem controlled_of_thin_upper (L : L1Sieve) {g h : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) (hp : ∀ᶠ n in atTop, 0 < h n)
    (hh : ∀ A B, Valid A B → (∀ᶠ n in atTop, side B n ≤ g n) →
      growth A B =O[atTop] h) : Controlled h := by
  by_contra hu
  obtain ⟨A,B,v,hb,he⟩ := exceed_thin L g hg h hp hu
  obtain ⟨C,hC⟩ := isBigO_iff.mp (hh A B v hb)
  obtain ⟨n,hn,hb',hp'⟩ := ((he C).and_eventually (hC.and hp)).exists
  rw [Real.norm_of_nonneg (growth_nonneg _ _ _), Real.norm_of_nonneg hp'.le] at hb'
  exact (not_le.mpr hn) hb'

/-- Sharp classification for every divergent cap bounded by some fixed
power of the logarithm. The only analytic premise is L1Sieve. -/
theorem controlled_iff_thin_upper (L : L1Sieve) (g : ℕ → ℝ)
    (hg : Tendsto g atTop atTop) {k : ℕ}
    (hk : g =O[atTop] (fun n : ℕ => (Real.log n)^k))
    (h : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < h n) :
    Controlled h ↔ ∀ A B, Valid A B → (∀ᶠ n in atTop, side B n ≤ g n) →
      growth A B =O[atTop] h :=
  ⟨fun hh A B v hb => (thin_upper hk hh A B v hb).isBigO,
    controlled_of_thin_upper L hg hp⟩

theorem controlled_iff_thin_strict (L : L1Sieve) (g : ℕ → ℝ)
    (hg : Tendsto g atTop atTop) {k : ℕ}
    (hk : g =O[atTop] (fun n : ℕ => (Real.log n)^k))
    (h : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < h n) :
    Controlled h ↔ ∀ A B, Valid A B → (∀ᶠ n in atTop, side B n ≤ g n) →
      growth A B =o[atTop] h :=
  ⟨thin_upper hk, fun hh =>
    controlled_of_thin_upper L hg hp (fun A B v hb => (hh A B v hb).isBigO)⟩

theorem controlled_iff_thin_log (L : L1Sieve) (g : ℕ → ℝ)
    (hg : Tendsto g atTop atTop) (h : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < h n) :
    Controlled h ↔ ∀ A B, Valid A B → (∀ᶠ n in atTop, side B n ≤ min (g n) (Real.log n)) →
      growth A B =O[atTop] h := by
  let r := fun n : ℕ => min (g n) (Real.log n)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [tendsto_atTop.mp hg C, highLog C] with n hn hn' using le_min hn hn'
  have hk : r =O[atTop] (fun n : ℕ => (Real.log n)^1) := by
    apply IsBigO.of_bound 1
    filter_upwards [tendsto_atTop.mp hr 0] with n hn
    rw [Real.norm_of_nonneg hn,one_mul,pow_one,Real.norm_eq_abs]
    exact (min_le_right _ _).trans (le_abs_self _)
  exact controlled_iff_thin_upper L r hr hk h hp

/-- Even a countable list of pairs with different polylogarithmic bounds
for their smaller sides can be beaten by one pair under any divergent cap.
The conclusion concerns arbitrarily late cutoffs and unbounded factors. -/
theorem no_countable_cofinal_thin (L : L1Sieve) (g : ℕ → ℝ)
    (hg : Tendsto g atTop atTop) (A B : ℕ → Set ℕ)
    (hv : ∀ i, Valid (A i) (B i))
    (hs : ∀ i, ∃ k : ℕ,
      (fun n => min (side (A i) n) (side (B i) n)) =O[atTop] (fun n : ℕ => (Real.log n)^k)) :
    ∃ C D : Set ℕ, Valid C D ∧ (∀ᶠ n in atTop, side D n ≤ g n) ∧
      ∀ i, ¬ (growth C D =O[atTop] growth (A i) (B i)) := by
  have hu (i m : ℕ) (_ : 1 ≤ m) : ∀ᶠ n in atTop, growth (A i) (B i) n ≤ gauge m n := by
    obtain ⟨k,hk⟩ := hs i
    have h := (growth_if_polylog_min (hv i) hk m).bound zero_lt_one
    filter_upwards [h,gauges_pos] with n hn hp
    rwa [Real.norm_of_nonneg (growth_nonneg _ _ _),Real.norm_of_nonneg (hp m).le,one_mul] at hn
  obtain ⟨h,hpos,hn,hbig⟩ := diagonal (fun i => growth (A i) (B i))
    (fun _ => growth_nonneg _ _) hu
  obtain ⟨C,D,v,hd,he⟩ := exceed_thin L g hg h hpos hn
  refine ⟨C,D,v,hd,fun i hi => ?_⟩
  obtain ⟨c,hc⟩ := isBigO_iff.mp (hi.trans (hbig i))
  obtain ⟨n,hlt,hb,hp⟩ := ((he c).and_eventually (hc.and hpos)).exists
  rw [Real.norm_of_nonneg (growth_nonneg _ _ _),Real.norm_of_nonneg hp.le] at hb
  exact (not_le.mpr hlt) hb

end Erdos432.Sift
end

/-! ## 42. Pairwise coprimality at distinct positions -/

section
namespace Erdos432.Sift
open Finset

structure Grid (A B : Finset ℕ) : Prop where
  left : 2 ≤ A.card
  right : 2 ≤ B.card
  apos : ∀ a ∈ A, 0 < a
  bpos : ∀ b ∈ B, 0 < b
  cop : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a ≠ c ∨ b ≠ d →
    Nat.Coprime (a+b) (c+d)

theorem Grid.swap {A B : Finset ℕ} (h : Grid A B) : Grid B A := by
  refine ⟨h.right,h.left,h.bpos,h.apos,?_⟩
  intro b hb a ha d hd c hc hne
  rw [add_comm b,add_comm d]
  exact h.cop a ha b hb c hc d hd hne.symm

def Small (A : Finset ℕ) (n : ℕ) : Prop := ∀ a ∈ A, a ≤ 2^n

end Erdos432.Sift
end

/-! ## 43. Controlling primes for a finite grid -/

section
/-!
# Finite prime constraints for extending a coprime grid

A common prime of a new and an old entry divides an old sum. A common
prime of two entries of the new row divides a nonzero column difference.
Each of these integers contributes at most m+1 distinct prime factors.
The two old rows guarantee that the forbidden residues omit a class.
-/

namespace Erdos432.Sift
open Finset

variable {A B : Finset ℕ} {n m p x : ℕ}

private lemma board_forbidden (hp : p.Prime) :
    x % p ∈ negShifts B p ↔ ∃ b ∈ B, p ∣ x + b := by
  rw [mem_negShifts hp.pos]
  simp only [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_zmod_eq_zero_iff_dvd]

/-- Two distinct old rows cannot both hit multiples of the same prime. -/
theorem Grid.negShifts_lt_prime (h : Grid A B) (hp : p.Prime) :
    (negShifts B p).card < p := by
  have sub : negShifts B p ⊆ range p :=
    fun b hb => mem_range.mpr (negShifts_lt hp.pos b hb)
  have ss : negShifts B p ⊂ range p := by
    refine ⟨sub, ?_⟩
    intro full
    obtain ⟨a,ha,c,hc,hne⟩ := one_lt_card.mp h.left
    obtain ⟨b,hb,hab⟩ := (board_forbidden (B := B) (x := a) hp).mp
      (full (mem_range.mpr (Nat.mod_lt a hp.pos)))
    obtain ⟨d,hd,hcd⟩ := (board_forbidden (B := B) (x := c) hp).mp
      (full (mem_range.mpr (Nat.mod_lt c hp.pos)))
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hab hcd
      (h.cop a ha b hb c hc d hd (Or.inl hne))
  exact (card_lt_card ss).trans_eq (card_range p)

private lemma board_factors (hx : x ≤ 2^m) : x.primeFactors.card ≤ m := by
  by_cases h : x = 0
  · simp [h]
  have hl : 2^x.primeFactors.card ≤ ∏ p ∈ x.primeFactors, p :=
    pow_card_le_prod _ (fun p => p) 2 (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd x)).trans hx))

private lemma board_insert (h : Grid A B) (hx : 0 < x) (hnew : x ∉ A)
    (old : ∀ a ∈ A, ∀ d ∈ B, ∀ b ∈ B, Nat.Coprime (x+b) (a+d))
    (row : ∀ b ∈ B, ∀ d ∈ B, b ≠ d → Nat.Coprime (x+b) (x+d)) :
    Grid (insert x A) B := by
  refine ⟨?_, h.right, ?_, h.bpos, ?_⟩
  · rw [card_insert_of_not_mem hnew]
    exact h.left.trans (Nat.le_succ _)
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hx
    · exact h.apos a ha
  · intro a ha b hb c hc d hd hne
    rcases mem_insert.mp ha with rfl | ha₀ <;> rcases mem_insert.mp hc with rfl | hc₀
    · exact row b hb d hd (hne.resolve_left (not_not.mpr rfl))
    · exact old c hc₀ d hd b hb
    · exact (old a ha₀ b hb d hd).symm
    · exact h.cop a ha₀ b hb c hc₀ d hd hne

theorem grid_control (h : Grid A B) (hn : 10 ≤ n) (hm : n ≤ m)
    (ha : A.card ≤ n) (hb : B.card ≤ n) (sa : Small A m) (sb : Small B m) :
    ∃ U : Finset ℕ, U.card ≤ n^3*m ∧
      (∀ p ∈ U, p.Prime ∧ p ≤ 2^(m+1) ∧ (negShifts B p).card < p) ∧
      ∀ x : ℕ, 0 < x → x ∉ A → (∀ p ∈ U, x%p ∉ negShifts B p) →
        Grid (insert x A) B := by
  let S := (A ×ˢ B).image (fun z => z.1 + z.2)
  let D := (B ×ˢ B).image (fun z => z.1 - z.2)
  let T := S ∪ D
  let U := T.biUnion Nat.primeFactors
  have hS (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ B) : a+b ∈ T :=
    mem_union_left _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
  have hD (b : ℕ) (hb : b ∈ B) (d : ℕ) (hd : d ∈ B) : b-d ∈ T :=
    mem_union_right _ (mem_image.mpr ⟨(b,d),mem_product.mpr ⟨hb,hd⟩,rfl⟩)
  have small (k : ℕ) (hk : k ∈ T) : k ≤ 2^(m+1) := by
    rw [pow_succ]
    rcases mem_union.mp hk with hs | hd
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hs
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      change a+b ≤ 2^m * 2
      have := sa a ha
      have := sb b hb
      omega
    · obtain ⟨⟨b,d⟩,hbd,rfl⟩ := mem_image.mp hd
      have := sb b (mem_product.mp hbd).1
      change b-d ≤ 2^m * 2
      omega
  have hU (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k ∈ T) (hk' : k ≠ 0)
      (hd : p ∣ k) : p ∈ U :=
    mem_biUnion.mpr ⟨k,hk,Nat.mem_primeFactors.mpr ⟨hp,hd,hk'⟩⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · have hs : S.card ≤ n*n := card_image_le.trans
      ((card_product A B).le.trans (Nat.mul_le_mul ha hb))
    have hd : D.card ≤ n*n := card_image_le.trans
      ((card_product B B).le.trans (Nat.mul_le_mul hb hb))
    have ht : T.card ≤ n*n + n*n := (card_union_le _ _).trans (Nat.add_le_add hs hd)
    have hu := sum_le_card_nsmul T (fun k => k.primeFactors.card) (m+1)
      (fun k hk => board_factors (small k hk))
    rw [smul_eq_mul] at hu
    calc
      U.card ≤ T.card*(m+1) := card_biUnion_le.trans hu
      _ ≤ (n*n+n*n)*(m+m) := Nat.mul_le_mul ht (by omega)
      _ = n*n*4*m := by ring
      _ ≤ n*n*n*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = n^3*m := by ring
  · intro p hp
    obtain ⟨k,hk,hpk⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hd,hk'⟩ := Nat.mem_primeFactors.mp hpk
    exact ⟨hp,(Nat.le_of_dvd (Nat.pos_of_ne_zero hk') hd).trans (small k hk),
      h.negShifts_lt_prime hp⟩
  · intro x hx hnew hfree
    have avoid (p : ℕ) (hp : p.Prime) (b : ℕ) (hb : b ∈ B) (hd : p ∣ x+b) :
        p ∉ U := fun hpu => hfree p hpu ((board_forbidden hp).mpr ⟨b,hb,hd⟩)
    refine board_insert h hx hnew ?_ ?_
    · intro a ha d hd b hb
      apply Nat.coprime_of_dvd'
      intro p hp hx' ha'
      exact (avoid p hp b hb hx' (hU p hp _ (hS a ha d hd)
        (by have := h.apos a ha; omega) ha')).elim
    · intro b hb d hd hne
      apply Nat.coprime_of_dvd'
      intro p hp hxb hxd
      apply False.elim
      apply avoid p hp b hb hxb
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hU p hp _ (hD d hd b hb) (Nat.sub_ne_zero_of_lt hlt)
          (by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hxd hxb)
      · exact hU p hp _ (hD b hb d hd) (Nat.sub_ne_zero_of_lt hgt)
          (by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hxb hxd)

end Erdos432.Sift
end

/-! ## 44. A column extension with a height bound -/

section
/-!
Extend a coprime grid by one column. The selected column is larger than
the original entries. An explicit bound on the prime product controls it.
-/

namespace Erdos432.Sift
open Finset

/-- A point above L avoiding a prescribed proper set of residues at each
prime of U. The choice also works when U is empty. -/
theorem avoid_above (U : Finset ℕ) (R : ℕ → Finset ℕ) (L : ℕ)
    (hu : ∀ p ∈ U, p.Prime ∧ (R p).card < p) :
    ∃ b : ℕ, L < b ∧ b ≤ (L+2)*(∏ p ∈ U, p) ∧ ∀ p ∈ U, b%p ∉ R p := by
  have pick (p : ℕ) : ∃ r : ℕ, p ∈ U → r < p ∧ r ∉ R p := by
    by_cases hp : p ∈ U
    · have he : ¬ range p ⊆ R p := by
        intro h
        have hc := card_le_card h
        rw [card_range] at hc
        exact (not_le.mpr (hu p hp).2) hc
      obtain ⟨r,hr,ht⟩ := not_subset.mp he
      exact ⟨r,fun _ => ⟨mem_range.mp hr,ht⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose r hr using pick
  have hn (p : ℕ) (h : p ∈ U) : id p ≠ 0 := (hu p h).1.ne_zero
  have hc : (U : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p hp q hq e => (Nat.coprime_primes (hu p hp).1 (hu q hq).1).mpr e
  let T := Nat.chineseRemainderOfFinset r id U hn hc
  let M := ∏ p ∈ U, p
  have ht : T.val < M := Nat.chineseRemainderOfFinset_lt_prod r id hn hc
  have hm : 1 ≤ M := Nat.zero_lt_of_lt ht
  let b := T.val + (L+1)*M
  refine ⟨b,?_,?_,?_⟩
  · have hl := Nat.mul_le_mul_left (L+1) hm
    unfold b
    omega
  · unfold b
    rw [show L+2 = (L+1)+1 by omega,add_mul (L+1) 1,one_mul]
    change T.val + (L+1)*M ≤ (L+1)*M + M
    omega
  · intro p hp
    have hd : p ∣ M := dvd_prod_of_mem id hp
    have he : b ≡ T.val [MOD p] := by
      have eq := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (L+1))).add_left T.val
      rwa [add_zero] at eq
    have hv : b % p = r p % p := he.trans (T.property p hp)
    rw [hv,Nat.mod_eq_of_lt (hr p hp).1]
    exact (hr p hp).2

private theorem column_size {U : Finset ℕ} {n : ℕ} (hn : 10 ≤ n)
    (hc : U.card ≤ n^3*n) (hp : ∀ p ∈ U, p ≤ 2^(n+1)) :
    (2^n+2)*(∏ p ∈ U, p) ≤ 2^(n^6) := by
  have hn' : 1 ≤ n := by omega
  have ht : 2 ≤ 2^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn'
  have hl : 2^n+2 ≤ 2^(n+1) := by rw [pow_succ]; omega
  have hprod : (∏ p ∈ U, p) ≤ (2^(n+1))^U.card :=
    (prod_le_prod (fun p _ => Nat.zero_le p) hp).trans_eq (prod_const _)
  refine (Nat.mul_le_mul hl hprod).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hc' : U.card ≤ n^4 := hc.trans_eq (pow_succ n 3).symm
  have hm : 1 ≤ n^4 := Nat.one_le_pow _ n hn'
  calc
    _ = (n+1)*(1+U.card) := by ring
    _ ≤ (2*n)*(2*n^4) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*n^5 := by ring
    _ ≤ n*n^5 := Nat.mul_le_mul_right _ (by omega)
    _ = n^6 := by ring

/-- The new column can be chosen beyond the current size bound. -/
theorem add_column_above {A B : Finset ℕ} {n : ℕ} (h : Grid A B) (hn : 10 ≤ n)
    (ha : A.card ≤ n) (hb : B.card ≤ n) (sa : Small A n) (sb : Small B n) :
    ∃ b : ℕ, 2^n < b ∧ b ≤ 2^(n^6) ∧ Grid A (insert b B) := by
  obtain ⟨U,hU,hp,hu⟩ := grid_control h.swap hn le_rfl hb ha sb sa
  obtain ⟨b,hb',hmax,hfree⟩ := avoid_above U (negShifts A) (2^n)
    (fun p hp' => ⟨(hp p hp').1,(hp p hp').2.2⟩)
  have hnew : b ∉ B := fun hh => (not_le.mpr hb') (sb b hh)
  exact ⟨b,hb',hmax.trans (column_size hn hU (fun p hh => (hp p hh).2.1)),
    (hu b (Nat.zero_lt_of_lt hb') hnew hfree).swap⟩

theorem add_column {A B : Finset ℕ} {n : ℕ} (h : Grid A B) (hn : 10 ≤ n)
    (ha : A.card ≤ n) (hb : B.card ≤ n) (sa : Small A n) (sb : Small B n) :
    ∃ b : ℕ, b ∉ B ∧ b ≤ 2^(n^6) ∧ Grid A (insert b B) := by
  obtain ⟨b,hb',hmax,hg⟩ := add_column_above h hn ha hb sa sb
  exact ⟨b,fun hh => (not_le.mpr hb') (sb b hh),hmax,hg⟩

end Erdos432.Sift
end

/-! ## 45. A row extension with a polynomial height bound -/

section
/-! Adding one positive row with a polynomial bound at fixed column count. -/

namespace Erdos432.Sift
open Filter Finset

private theorem polynomial_below_two_pow (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ D ≤ 2 ^ n := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) D
    (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [h.bound (show (0 : ℝ) < 1 by norm_num)] with n hn
  simp only [one_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) D),
    Real.norm_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n)] at hn
  exact_mod_cast hn

/-- Uniformly over all grids with r columns and at most n rows, adjoining
one positive row is possible between (n+1)^r and a fixed power of n. -/
theorem add_row (r : ℕ) : ∃ D T : ℕ, ∀ {A B : Finset ℕ} {n : ℕ}, T ≤ n →
    Grid A B → A.card ≤ n → B.card = r → Small A (n^6) → Small B (n^6) →
    ∃ a : ℕ, a ∉ A ∧ a+1 ≤ n^D ∧ a ≤ 2^n ∧ (n+1)^r ≤ a ∧ Grid (insert a A) B := by
  let s := 15*r*(r+1)+1
  let D := (10+2*r)*(40*s)
  obtain ⟨K,_,hav⟩ := polynomial_avoidance r s (by unfold s; omega) (by unfold s; omega)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (polynomial_below_two_pow D)
  refine ⟨D, 10+r+K+L, ?_⟩
  intro A B n hn h ha hb sa sb
  obtain ⟨U,hu,hp,hgrid⟩ := grid_control h (by omega : 10 ≤ n)
    (Nat.le_self_pow (by decide : 6 ≠ 0) n) ha (by omega) sa sb
  obtain ⟨a,he,hf,havoid⟩ := hav U (A ∪ range ((n+1)^r)) (negShifts B) fun p hpu =>
    ⟨(hp p hpu).1, (hp p hpu).2.2, card_image_le.trans hb.le,
      negShifts_lt (hp p hpu).1.pos⟩
  have haa : a ∉ A := fun hm => hf (mem_union_left _ hm)
  have hlarge : (n+1)^r ≤ a := le_of_not_gt fun ht =>
    hf (mem_union_right _ (mem_range.mpr ht))
  have hbound : K + U.card + (A ∪ range ((n+1)^r)).card ≤ n^(10+2*r) := by
    rw [← pow_add] at hu
    have hn10 : 10 ≤ n := by omega
    have hnpos : 0 < n := by omega
    have hn9 : n ≤ n^9 := Nat.le_self_pow (by decide : 9 ≠ 0) n
    have hcard := card_union_le A (range ((n+1)^r))
    rw [card_range] at hcard
    have hu9 : U.card ≤ n^9 := hu
    have hr : (n+1)^r ≤ n^(2*r) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith only [hn10]) _
    have h9 := Nat.pow_le_pow_right hnpos (show 9 ≤ 9+2*r by omega)
    have h2 := Nat.pow_le_pow_right hnpos (show 2*r ≤ 9+2*r by omega)
    calc
      _ ≤ 4 * n ^ (9+2*r) := by omega
      _ ≤ n * n ^ (9+2*r) := Nat.mul_le_mul_right _ (by omega)
      _ = n^(10+2*r) := by rw [mul_comm, ← pow_succ, show 9+2*r+1 = 10+2*r by omega]
  have hpow : a+1 ≤ n^D := by
    unfold D
    rw [pow_mul]
    exact le_trans he (Nat.pow_le_pow_left hbound _)
  exact ⟨a,haa,hpow,(Nat.le_succ a).trans (hpow.trans (hL n (by omega))),hlarge,
    hgrid a (lt_of_lt_of_le (by positivity) hlarge) haa havoid⟩

end Erdos432.Sift
end

/-! ## 46. Deadlines for ordinary rows -/

section
namespace Erdos432.Sift
open Finset Filter

/-- A polynomial bound with degree depending on the current number of columns. -/
def RowStep : Prop :=
  ∀ r : ℕ, ∃ D T : ℕ, ∀ {A B : Finset ℕ} {n : ℕ}, T ≤ n → Grid A B →
    A.card ≤ n → B.card = r → Small A (n^6) → Small B (n^6) →
      ∃ a : ℕ, a ∉ A ∧ a+1 ≤ n^D ∧ a ≤ 2^n ∧ (n+1)^r ≤ a ∧ Grid (insert a A) B

def ColumnStep : Prop :=
  ∀ {A B : Finset ℕ} {n : ℕ}, Grid A B → 10 ≤ n → A.card ≤ n → B.card ≤ n →
    Small A n → Small B n → ∃ b : ℕ, b ∉ B ∧ b ≤ 2^(n^6) ∧ Grid A (insert b B)

def SubPower (f : ℕ → ℕ) : Prop :=
  ∀ D : ℕ, ∀ᶠ x : ℕ in atTop, f x ^ D ≤ x

lemma deadline {f : ℕ → ℕ} (hf : SubPower f) (ht : Tendsto f atTop atTop) (D : ℕ) :
    ∃ t : ℕ, ∀ n ≥ t, ∀ x : ℕ, n < 2*f x → n^D ≤ x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hf (2*D)).and (ht.eventually (eventually_ge_atTop 2)))
  refine ⟨(range N).sup (fun x => 2*f x), fun n hn x hx => ?_⟩
  have h : N ≤ x := by
    by_contra! hu
    have h' := le_sup (f := fun y => 2*f y) (mem_range.mpr hu)
    exact (not_le.mpr hx) (h'.trans hn)
  obtain ⟨h₁,h₂⟩ := hN x h
  rw [pow_mul] at h₁
  exact le_trans (Nat.pow_le_pow_left (by nlinarith : n ≤ f x ^ 2) D) h₁

lemma Small.mono {A : Finset ℕ} {n m : ℕ} (h : Small A n) (hm : n ≤ m) : Small A m :=
  fun a ha => (h a ha).trans (Nat.pow_le_pow_right (by decide) hm)

structure Board (f : ℕ → ℕ) (c : ℕ) where
  A : Finset ℕ
  B : Finset ℕ
  n : ℕ
  grid : Grid A B
  one : 1 ∈ B
  hn : 10 ≤ n
  ha : A.card ≤ n
  hb : B.card < n
  sa : Small A (n^6)
  sb : Small B (n^6)
  tally : ∀ x : ℕ, min n (2*f x) ≤ c + (A.filter (fun a => a+1 ≤ x)).card

theorem init_grid : Grid {2,10} {1,3} := by
  constructor
  · decide
  · decide
  · simp
  · simp
  · simp only [mem_insert, mem_singleton]
    rintro a (rfl|rfl) b (rfl|rfl) u (rfl|rfl) v (rfl|rfl) <;> decide

def Board.init (f : ℕ → ℕ) (c : ℕ) (hc : 10 ≤ c) : Board f c where
  A := {2,10}
  B := {1,3}
  n := c
  grid := init_grid
  one := by simp
  hn := hc
  ha := le_trans (by decide : ({2,10} : Finset ℕ).card ≤ 10) hc
  hb := lt_of_lt_of_le (by decide : ({1,3} : Finset ℕ).card < 10) hc
  sa := Small.mono (n := 4) (by simp [Small]) (le_trans (by omega) (Nat.le_self_pow (by decide) c))
  sb := Small.mono (n := 4) (by simp [Small]) (le_trans (by omega) (Nat.le_self_pow (by decide) c))
  tally := fun _ => (min_le_left _ _).trans (Nat.le_add_right _ _)

def Scheduled (f : ℕ → ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ (c : ℕ) (w : Board f c), T w.B.card ≤ w.n →
    ∃ a : ℕ, a ∉ w.A ∧ (∀ x, w.n < 2*f x → a+1 ≤ x) ∧
      a ≤ 2^w.n ∧ (w.n+1)^w.B.card ≤ a ∧ Grid (insert a w.A) w.B

theorem schedule (hr : RowStep) {f : ℕ → ℕ} (hf : SubPower f) (ht : Tendsto f atTop atTop) :
    ∃ T, Scheduled f T := by
  choose D K h using hr
  choose L hL using fun r => deadline hf ht (D r)
  refine ⟨fun r => max (K r) (L r), fun c w hw => ?_⟩
  obtain ⟨a,ha,hb,hc,hd⟩ := h w.B.card (max_le_iff.mp hw).1 w.grid w.ha rfl w.sa w.sb
  exact ⟨a,ha,fun x hx => hb.trans (hL _ _ (max_le_iff.mp hw).2 x hx),hc,hd⟩

end Erdos432.Sift
end

/-! ## 47. Inserting rows between column extensions -/

section
namespace Erdos432.Sift
open Finset Filter

variable {f T : ℕ → ℕ} {c : ℕ}

def Delay (w v : Board f c) : Prop :=
  ∀ d ≤ w.B.card, ∀ x : ℕ, (v.A.filter (· ≤ x)).card^d ≤ x ∨
    (v.A.filter (· ≤ x)).card ≤ (w.A.filter (· ≤ x)).card

theorem Board.fill (w : Board f c) (hs : Scheduled f T) (ht : T w.B.card ≤ w.n) :
    ∀ l ≥ w.n, ∃ v : Board f c, w.A ⊆ v.A ∧ v.B = w.B ∧ v.n = l ∧
      Small v.A (max (w.n^6) l) ∧ Delay w v := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact ⟨w, Subset.rfl, rfl, rfl, w.sa.mono (le_max_left _ _),fun _ _ _ => Or.inr le_rfl⟩
  | succ l hl ih =>
    obtain ⟨v,hav,hbv,hnv,hsv,hdelay⟩ := ih
    obtain ⟨a,ha,hx,hbound,hlo,hg⟩ := hs c v (by rw [hbv,hnv]; omega)
    have hn : 10 ≤ l+1 := by have := v.hn; omega
    have hA : (insert a v.A).card ≤ l+1 := by
      rw [card_insert_of_not_mem ha]
      have := v.ha
      omega
    have hB : v.B.card < l+1 := by have := v.hb; omega
    have hpow : l ≤ (l+1)^6 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    have hsA : Small (insert a v.A) ((l+1)^6) := by
      intro b hb
      rcases mem_insert.mp hb with rfl|h
      · exact hbound.trans (Nat.pow_le_pow_right (by decide) (hnv.le.trans hpow))
      · exact v.sa.mono (Nat.pow_le_pow_left (by omega : v.n ≤ l+1) _) _ h
    have hsB := v.sb.mono (Nat.pow_le_pow_left (by omega : v.n ≤ l+1) 6)
    have htally (x : ℕ) :
        min (l+1) (2*f x) ≤ c + ((insert a v.A).filter (fun b => b+1 ≤ x)).card := by
      have ht' := v.tally x
      rw [filter_insert]
      split
      · rw [card_insert_of_not_mem (fun h => ha (mem_filter.mp h).1)]
        omega
      · have : ¬ v.n < 2*f x := fun h => by have := hx x h; omega
        omega
    refine ⟨⟨insert a v.A, v.B, l+1,hg,v.one,hn,hA,hB,hsA,hsB,htally⟩,
      hav.trans (subset_insert _ _), hbv, rfl, ?_, ?_⟩
    case refine_2 =>
      intro d hd x
      change ((insert a v.A).filter (· ≤ x)).card^d ≤ x ∨
        ((insert a v.A).filter (· ≤ x)).card ≤ _
      by_cases hx' : a ≤ x
      · left
        have hu : ((insert a v.A).filter (· ≤ x)).card ≤ v.n+1 :=
          (card_filter_le _ _).trans (by omega)
        exact (Nat.pow_le_pow_left hu d).trans
          ((Nat.pow_le_pow_right (by omega : 0 < v.n+1) (by rw [hbv]; exact hd)).trans
            (hlo.trans hx'))
      · rw [filter_insert, if_neg hx']
        exact hdelay d hd x
    change Small (insert a v.A) _
    intro b hb
    rcases mem_insert.mp hb with rfl|h
    · exact hbound.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hsv.mono (by omega : max (w.n^6) l ≤ max (w.n^6) (l+1)) b h

def Ready (f T : ℕ → ℕ) (c : ℕ) := {w : Board f c // T w.B.card ≤ w.n}

theorem advance (hs : Scheduled f T) (hc : ColumnStep) (u : Ready f T c) :
    ∃ z : Ready f T c, u.val.A ⊆ z.val.A ∧ u.val.B ⊆ z.val.B ∧
      u.val.n < z.val.n ∧ u.val.B.card < z.val.B.card ∧ Delay u.val z.val := by
  let w := u.val
  let l := w.n^6 + w.n + 1 + T (w.B.card + 1)
  have hl : w.n < l := by unfold l; omega
  have hl' : w.n^6 ≤ l := by unfold l; omega
  obtain ⟨v,ha,hb,hn,hA,hdelay⟩ := w.fill hs u.property l hl.le
  rw [max_eq_right hl'] at hA
  have hv : v.A.card ≤ l := hn ▸ v.ha
  have hp : v.B.card < w.n := by rw [hb]; exact w.hb
  have hn' : 10 ≤ l := w.hn.trans hl.le
  have hB : Small v.B l := by rw [hb]; exact w.sb.mono hl'
  obtain ⟨b,hb',hs',hg⟩ := hc v.grid hn' hv (hp.le.trans hl.le) hA hB
  have he : (insert b v.B).card = w.B.card + 1 := by rw [card_insert_of_not_mem hb',hb]
  have hlt : (insert b v.B).card < l := by rw [he]; have := w.hb; omega
  have hsB : Small (insert b v.B) (l^6) := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact hs'
    · exact hB.mono (Nat.le_self_pow (by decide) _) y h
  let z : Board f c := ⟨v.A,insert b v.B,l,hg,mem_insert_of_mem v.one,hn',hv,hlt,
    hA.mono (Nat.le_self_pow (by decide) _),hsB,by rw [← hn]; exact v.tally⟩
  have hz : T z.B.card ≤ z.n := by
    change T (insert b v.B).card ≤ l
    rw [he]
    unfold l
    omega
  refine ⟨⟨z,hz⟩,ha,?_,hl,?_,hdelay⟩
  · change w.B ⊆ insert b v.B
    rw [hb]
    exact subset_insert _ _
  · change w.B.card < (insert b v.B).card
    rw [he]
    omega

end Erdos432.Sift
end

/-! ## 48. A subpower upper bound for the union of the rows -/

section
namespace Erdos432.Sift
open Finset Filter

theorem sparse_union {f : ℕ → ℕ} {c : ℕ} (s : ℕ → Board f c)
    (ha : Monotone fun i => (s i).A) (hm : StrictMono fun i => (s i).B.card)
    (hd : ∀ i, Delay (s i) (s (i+1))) :
    SubPower (fun x => (Truncation.cut {a | ∃ i, a ∈ (s i).A} x).card) := by
  intro d
  filter_upwards [eventually_ge_atTop ((s d).A.card ^ d)] with x hx
  have hl (i : ℕ) : ((s i).A.filter (· ≤ x)).card ^ d ≤ x := by
    induction i with
    | zero =>
      exact (Nat.pow_le_pow_left ((card_filter_le ..).trans (card_le_card (ha (Nat.zero_le d)))) _).trans hx
    | succ i ih =>
      by_cases h : d ≤ i
      · rcases hd i d (h.trans (hm.id_le i)) x with h₁|h₂
        · exact h₁
        · exact (Nat.pow_le_pow_left h₂ _).trans ih
      · exact (Nat.pow_le_pow_left ((card_filter_le ..).trans
          (card_le_card (ha (by omega : i+1 ≤ d)))) _).trans hx
  let U := Truncation.cut {a | ∃ i, a ∈ (s i).A} x
  have hw (a : ℕ) : ∃ i, a ∈ U → a ∈ (s i).A := by
    by_cases h : a ∈ U
    · obtain ⟨i,hi⟩ := (Truncation.mem_cut.mp h).1
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose t ht using hw
  have hsub : U ⊆ (s (U.sup t)).A.filter (· ≤ x) := by
    intro a he
    exact mem_filter.mpr ⟨ha (le_sup (f := t) he) (ht a he), (Truncation.mem_cut.mp he).2⟩
  exact (Nat.pow_le_pow_left (card_le_card hsub) d).trans (hl _)

end Erdos432.Sift
end

/-! ## 49. Constructing the fixed infinite grid -/

section
namespace Erdos432.Sift
open Finset Filter Asymptotics
open scoped Pointwise

structure Full (A B : Set ℕ) : Prop where
  ia : A.Infinite
  ib : B.Infinite
  apos : ∀ a ∈ A, 0 < a
  bpos : ∀ b ∈ B, 0 < b
  one : 1 ∈ B
  cop : ∀ a ∈ A, ∀ b ∈ B, ∀ u ∈ A, ∀ v ∈ B, a ≠ u ∨ b ≠ v →
    Nat.Coprime (a+b) (u+v)

theorem Full.valid {A B : Set ℕ} (h : Full A B) : Valid A B := by
  refine ⟨h.ia,h.ib,?_⟩
  intro x hx y hy hne
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hy
  exact h.cop a ha b hb u hu v hv (by omega)

theorem Full.thin {A B : Set ℕ} (h : Full A B) (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ D : Set ℕ, Full A D ∧ (∀ᶠ n in atTop, side D n ≤ min (g n) (Real.log n)) ∧
      ∀ m, growth A D =o[atTop] gauge m := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨D,hd,hi,ho,he⟩ := thin_set h.ib h.one (fun n => min (g n) (Real.log n)) (by
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [tendsto_atTop.mp hg c, tendsto_atTop.mp hl c] with n h₁ h₂
    exact le_min h₁ h₂)
  have hc : Full A D :=
    ⟨h.ia,hi,h.apos,fun b hb => h.bpos _ (hd hb),ho,
      fun a ha b hb u hu v hv => h.cop a ha b (hd hb) u hu v (hd hv)⟩
  refine ⟨D,hc,he,growth_if_polylog hc.valid (k := 1) ?_⟩
  apply IsBigO.of_bound 1
  filter_upwards [he] with n hn
  rw [Real.norm_of_nonneg (side_nonneg D n), one_mul, pow_one]
  exact (hn.trans (min_le_right _ _)).trans (le_abs_self _)

def ManyRows (A : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∃ U : Finset ℕ, (U : Set ℕ) ⊆ A ∧ f x ≤ U.card ∧ ∀ a ∈ U, a+1 ≤ x

theorem ManyRows.lower {A B : Set ℕ} {f : ℕ → ℕ} (h : ManyRows A f) (hb : 1 ∈ B) :
    ∀ᶠ n in atTop, f n ≤ sumsetCounting A B n := by
  filter_upwards [h] with n hn
  obtain ⟨U,hu,he,hb'⟩ := hn
  exact he.trans (Table.count_rows U hu hb (by decide) hb')

theorem ManyRows.infinite {A : Set ℕ} {f : ℕ → ℕ} (h : ManyRows A f)
    (ht : Tendsto f atTop atTop) : A.Infinite := by
  intro hf
  obtain ⟨x,⟨U,hU,he,_⟩,hx⟩ := (h.and (ht.eventually (eventually_gt_atTop A.ncard))).exists
  have hb : U.card ≤ A.ncard := by
    rw [← Set.ncard_coe_Finset]
    exact Set.ncard_le_ncard hU hf
  exact (not_le.mpr hx) (he.trans hb)

/-- An infinite coprime grid with a prescribed subpower floor at every late cutoff. -/
theorem grid_floor (f : ℕ → ℕ) (hf : SubPower f) (ht : Tendsto f atTop atTop) :
    ∃ A B : Set ℕ, Full A B ∧ ManyRows A f ∧ SubPower (fun n => (Truncation.cut A n).card) := by
  obtain ⟨T,hs⟩ := schedule add_row hf ht
  let c := 10 + T 2
  let w := Board.init f c (by unfold c; omega)
  have h0 : T w.B.card ≤ w.n := by
    change T ({1,3} : Finset ℕ).card ≤ c
    rw [show ({1,3} : Finset ℕ).card = 2 by decide]
    unfold c
    omega
  choose step hstep using advance (c := c) hs (@add_column)
  let v : ℕ → Ready f T c := Nat.rec ⟨w,h0⟩ (fun _ u => step u)
  let s : ℕ → Board f c := fun i => (v i).val
  have ha : Monotone fun i => (s i).A :=
    monotone_nat_of_le_succ fun i => (hstep (v i)).1
  have hb : Monotone fun i => (s i).B :=
    monotone_nat_of_le_succ fun i => (hstep (v i)).2.1
  have hn : StrictMono fun i => (s i).n :=
    strictMono_nat_of_lt_succ fun i => (hstep (v i)).2.2.1
  have hm : StrictMono fun i => (s i).B.card :=
    strictMono_nat_of_lt_succ fun i => (hstep (v i)).2.2.2.1
  let A := {a | ∃ i, a ∈ (s i).A}
  let B := {b | ∃ i, b ∈ (s i).B}
  have hr : ManyRows A f := by
    filter_upwards [ht.eventually (eventually_ge_atTop c)] with x hx
    let i := 2*f x
    let U := (s i).A.filter (fun a => a+1 ≤ x)
    have ht' := (s i).tally x
    rw [min_eq_right (show 2*f x ≤ (s i).n from hn.id_le i)] at ht'
    refine ⟨U,fun a hu => ⟨i,(mem_filter.mp hu).1⟩,?_,fun a hu => (mem_filter.mp hu).2⟩
    change c ≤ f x at hx
    change 2*f x ≤ c + U.card at ht'
    omega
  have hi : B.Infinite := by
    intro hfin
    let i := B.ncard+1
    have hsub : ((s i).B : Set ℕ) ⊆ B := fun _ h => ⟨i,h⟩
    have ht' := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_Finset] at ht'
    exact (Nat.not_succ_le_self B.ncard) ((hm.id_le i).trans ht')
  refine ⟨A,B,⟨hr.infinite ht,hi,?_,?_,⟨0,(s 0).one⟩,?_⟩,hr,sparse_union s ha hm (fun i => (hstep (v i)).2.2.2.2)⟩
  · rintro a ⟨i,hei⟩
    exact (s i).grid.apos _ hei
  · rintro b ⟨i,hei⟩
    exact (s i).grid.bpos _ hei
  · rintro a ⟨i,h₁⟩ b ⟨j,h₂⟩ u ⟨k,h₃⟩ y ⟨l,h₄⟩ hne
    let m := i+j+k+l
    exact (s m).grid.cop _ (ha (by unfold m; omega : i ≤ m) h₁)
      _ (hb (by unfold m; omega : j ≤ m) h₂)
      _ (ha (by unfold m; omega : k ≤ m) h₃)
      _ (hb (by unfold m; omega : l ≤ m) h₄) hne

end Erdos432.Sift
end

/-! ## 50. Subpower bounds for the sumset -/

section
/-!
# Subpower counts for sumsets and logarithmically sparse sets
-/

namespace Erdos432.Sift
open Filter Truncation

theorem polysmall_sum {A B : Set ℕ}
    (hA : SubPower (fun n => (Truncation.cut A n).card))
    (hB : SubPower (fun n => (Truncation.cut B n).card)) :
    SubPower (sumsetCounting A B) := by
  intro D
  filter_upwards [hA (2*D), hB (2*D)] with n ha hb
  have h := growth_le_product A B n
  unfold growth at h
  have hp : sumsetCounting A B n ≤ (cut A n).card * (cut B n).card := by
    exact_mod_cast h
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, mul_comm D 2]
  refine (Nat.pow_le_pow_left hp _).trans ?_
  rw [mul_pow, sq n]
  exact Nat.mul_le_mul ha hb

theorem log_implies_small {B : Set ℕ}
    (h : ∀ᶠ n in atTop, side B n ≤ Real.log n) :
    SubPower (fun n => (Truncation.cut B n).card) := by
  intro D
  have hl : ∀ᶠ n : ℕ in atTop, ‖Real.log n ^ D‖ ≤ 1 * ‖(n:ℝ)‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := D)).comp_tendsto tendsto_natCast_atTop_atTop
      |>.bound zero_lt_one
  filter_upwards [h, hl] with n hn hl'
  have hb := side_nonneg B n
  rw [Real.norm_of_nonneg (pow_nonneg (hb.trans hn) D),
    Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hl'
  have hp := (pow_le_pow_left₀ hb hn D).trans hl'
  unfold side at hp
  exact_mod_cast hp

end Erdos432.Sift
end

/-! ## 51. Real-valued floors -/

section
/-!
# Passing from a real growth target to natural row counts

Taking the ceiling of the maximum of F and the logarithm forces divergence.
Once that maximum reaches two, rounding up costs at most a square.
-/

namespace Erdos432.Sift
open Filter

theorem floor_majorant (F : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 1 ≤ F n)
    (h : Tendsto (fun n : ℕ => Real.log (F n) / Real.log n) atTop (nhds 0)) :
    ∃ f : ℕ → ℕ, SubPower f ∧ Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, F n ≤ f n := by
  let g := fun n : ℕ => max (F n) (Real.log n)
  have hg : Tendsto g atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right (F n) (Real.log n))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨fun n => ⌈g n⌉₊, ?_, tendsto_nat_ceil_atTop.comp hg,
    Eventually.of_forall (fun n => (le_max_left _ _).trans (Nat.le_ceil (g n)))⟩
  intro D
  have ht := h.const_mul ((2*D : ℕ) : ℝ)
  rw [mul_zero] at ht
  have hl : ∀ᶠ n : ℕ in atTop, ‖Real.log n ^ (2*D)‖ ≤ 1 * ‖(n:ℝ)‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := 2*D)).comp_tendsto tendsto_natCast_atTop_atTop
      |>.bound zero_lt_one
  filter_upwards [hp, hg.eventually (eventually_ge_atTop 2), ht.eventually_le_const zero_lt_one,
      hl, eventually_ge_atTop 2] with n hn hg2 hr hl' hn2
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn2
  have hlpos := Real.log_pos hn'
  have hf : 0 < F n := zero_lt_one.trans_le hn
  have hF : F n ^ (2*D) ≤ (n : ℝ) := by
    apply (Real.log_le_log_iff (pow_pos hf _) (zero_lt_one.trans hn')).mp
    rw [Real.log_pow]
    rw [← mul_div_assoc, div_le_iff₀ hlpos, one_mul] at hr
    exact hr
  rw [Real.norm_of_nonneg (pow_nonneg hlpos.le _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hl'
  have hg' : g n ^ (2*D) ≤ (n : ℝ) := by
    unfold g
    rcases le_total (F n) (Real.log n) with he | he
    · rwa [max_eq_right he]
    · rwa [max_eq_left he]
  have hceil : (⌈g n⌉₊ : ℝ) ≤ g n ^ 2 :=
    (Nat.ceil_lt_add_one (by linarith only [hg2] : 0 ≤ g n)).le.trans
      (by nlinarith only [hg2])
  rw [pow_mul] at hg'
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil D).trans hg'

end Erdos432.Sift
end

/-! ## 52. A common majorant for subpower functions -/

section
/-! A single subpower bound growing faster than each member of a countable family. -/
namespace Erdos432.Sift
open Filter Finset

/-- At stage k, bound the squares of all k+1 candidates and the stage counter
to each of the first k+1 powers. The latest available stage tends to infinity. -/
theorem slow_majorant (g : ℕ → ℕ → ℕ) (h : ∀ i, SubPower (g i)) :
    ∃ f : ℕ → ℕ, SubPower f ∧ Tendsto f atTop atTop ∧
      ∀ i C : ℕ, ∀ᶠ n in atTop, C * g i n < f n := by
  let M (k n : ℕ) := max (k+1) ((range (k+1)).sup fun i => g i n)
  have hb (k : ℕ) : ∀ᶠ n in atTop, ∀ D ∈ range (k+1), (M k n ^ 2) ^ D ≤ n := by
    apply (eventually_all_finset _).mpr
    intro D _
    have hg : ∀ᶠ n in atTop, ∀ i ∈ range (k+1), g i n ^ (2*D) ≤ n :=
      (eventually_all_finset _).mpr fun i _ => h i (2*D)
    filter_upwards [hg, eventually_ge_atTop ((k+1)^(2*D))] with n hn hkn
    obtain ⟨i,hi,he⟩ := (range (k+1)).exists_mem_eq_sup
      ⟨k, mem_range.mpr (Nat.lt_succ_self k)⟩ (fun i => g i n)
    unfold M
    rw [← pow_mul, he]
    rcases le_total (k+1) (g i n) with ht | ht
    · rw [max_eq_right ht]
      exact hn i hi
    · rw [max_eq_left ht]
      exact hkn
  choose T hT using fun k => eventually_atTop.mp (hb k)
  let ready (n : ℕ) := (range (n+1)).filter fun k => T k ≤ n
  let stage (n : ℕ) := (ready n).sup id
  have hready (k : ℕ) : ∀ᶠ n in atTop, k ∈ ready n := by
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (T k)] with n hn ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),ht⟩
  have hl : Tendsto stage atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (hready k).mono fun _ hk => le_sup (f := id) hk
  have hm (n : ℕ) : stage n < M (stage n) n :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  refine ⟨fun n => M (stage n) n ^ 2, ?_, ?_, ?_⟩
  · intro D
    filter_upwards [hready D, hl.eventually (eventually_ge_atTop D)] with n hr hd
    obtain ⟨k,hk,he⟩ := (ready n).exists_mem_eq_sup ⟨D, hr⟩ id
    have hmem : stage n ∈ ready n := by
      unfold stage
      rw [he]
      exact hk
    exact hT _ n (mem_filter.mp hmem).2 D (mem_range.mpr (Nat.lt_succ_of_le hd))
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [hl.eventually (eventually_ge_atTop b)] with n hn
    exact (hn.trans (hm n).le).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  · intro i C
    filter_upwards [hl.eventually (eventually_ge_atTop i),
      hl.eventually (eventually_ge_atTop C)] with n hi hc
    have hgn : g i n ≤ M (stage n) n :=
      (le_sup (s := range (stage n+1)) (f := fun j => g j n)
        (mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right _ _)
    have hcn := lt_of_le_of_lt hc (hm n)
    rw [sq]
    exact (Nat.mul_le_mul_left C hgn).trans_lt
      (Nat.mul_lt_mul_of_pos_right hcn (lt_of_le_of_lt (Nat.zero_le _) hcn))

end Erdos432.Sift
end

/-! ## 53. All-scale bounds and simultaneous domination -/

section
namespace Erdos432.Sift
open Filter Asymptotics

/-- One pair of fixed infinite sets. Both the floor and the subpower ceiling
hold eventually. The second summand can be as sparse as requested. -/
theorem subpower_window (f : ℕ → ℕ) (hf : SubPower f) (ht : Tendsto f atTop atTop)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ A B : Set ℕ, Full A B ∧ Valid A B ∧ ManyRows A f ∧
      (∀ᶠ n in atTop, side B n ≤ g n) ∧ SubPower (sumsetCounting A B) ∧
      (∀ᶠ n in atTop, f n ≤ sumsetCounting A B n) ∧
      ∀ m, growth A B =o[atTop] gauge m := by
  obtain ⟨A,B,h,hr,hA⟩ := grid_floor f hf ht
  obtain ⟨D,hD,hthin,hu⟩ := h.thin g hg
  have hs := log_implies_small (B := D) (hthin.mono fun _ hl => hl.trans (min_le_right ..))
  exact ⟨A,D,hD,hD.valid,hr,hthin.mono (fun _ hl => hl.trans (min_le_left ..)),
    polysmall_sum hA hs, hr.lower hD.one, hu⟩

/-- Real all-scale lower bound in the form of Davis, with a subpower upper
bound for the very same sumset and arbitrary thinning of the second set. -/
theorem davis (F : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 1 ≤ F n)
    (h : Tendsto (fun n : ℕ => Real.log (F n) / Real.log n) atTop (nhds 0))
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ A B : Set ℕ, Full A B ∧ Valid A B ∧ (∀ᶠ n in atTop, side B n ≤ g n) ∧
      SubPower (sumsetCounting A B) ∧ (∀ᶠ n in atTop, F n ≤ growth A B n) ∧
      (∀ᶠ n in atTop, ∃ U : Finset ℕ, (U : Set ℕ) ⊆ A ∧ F n ≤ U.card ∧ ∀ a ∈ U, a+1 ≤ n) := by
  obtain ⟨f,hf,ht,hf'⟩ := floor_majorant F hp h
  obtain ⟨A,B,hfull,hv,hr,hd,hs,hl,_⟩ := subpower_window f hf ht g hg
  refine ⟨A,B,hfull,hv,hd,hs,?_,?_⟩
  · filter_upwards [hf',hl] with n h₁ h₂
    exact h₁.trans (Nat.cast_le.mpr h₂)
  · filter_upwards [hf',hr] with n h₁ h₂
    obtain ⟨U,hu,he,hh⟩ := h₂
    exact ⟨U,hu,h₁.trans (Nat.cast_le.mpr he),hh⟩

/-- Every countable family of subpower functions is dominated at all late
cutoffs, with arbitrarily large factors, by one subpower grid count. -/
theorem dominate_subpower (u : ℕ → ℕ → ℕ) (hu : ∀ i, SubPower (u i))
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ A B : Set ℕ, Full A B ∧ Valid A B ∧ (∀ᶠ n in atTop, side B n ≤ g n) ∧
      SubPower (sumsetCounting A B) ∧
      ∀ i C : ℕ, ∀ᶠ n in atTop, C * u i n < sumsetCounting A B n := by
  obtain ⟨f,hf,ht,hbig⟩ := slow_majorant u hu
  obtain ⟨A,B,hfull,hv,_,hd,hs,hl,_⟩ := subpower_window f hf ht g hg
  refine ⟨A,B,hfull,hv,hd,hs,fun i C => ?_⟩
  filter_upwards [hbig i C,hl] with n h₁ h₂
  exact h₁.trans_le h₂

end Erdos432.Sift
end

/-! ## 54. Common cutoffs for a potential counterexample -/

section
/-!
If the sumset fails a logarithmic saving, there is a common sequence of
large cutoffs along which neither side is bounded by any logarithmic power.
-/

namespace Erdos432.Sift
open Filter Asymptotics

/-- At the i-th selected cutoff one may prescribe the power, multiplier
and a lower bound for the cutoff before choosing the sequence. -/
theorem two_large_prescribed {A B : Set ℕ} (v : Valid A B) {m : ℕ}
    (h : ¬ growth A B =o[atTop] gauge m) (k : ℕ → ℕ) (C : ℕ → ℝ) (b : ℕ → ℕ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, b i < s i ∧
      gauge (m+1) (s i) < growth A B (s i) ∧
      C i * (Real.log (s i))^(k i) < min (side A (s i)) (side B (s i)) := by
  have hf : ∃ᶠ n in atTop, gauge (m+1) n < growth A B n := by
    by_contra hbad
    have hh := (not_frequently.mp hbad).mono fun _ hn => le_of_not_gt hn
    exact h ((norm_comp (growth_nonneg A B) hh).trans_isLittleO (gauge_step m))
  have step (i L : ℕ) : ∃ n > L, b i < n ∧ gauge (m+1) n < growth A B n ∧
      C i * (Real.log n)^(k i) < min (side A n) (side B n) := by
    obtain ⟨n,hn,hl,hb,ht⟩ := (hf.and_eventually ((eventually_gt_atTop L).and
      ((eventually_gt_atTop (b i)).and (dense_cutoffs_force_large_sides v (m+1) (k i) (C i))))).exists
    exact ⟨n,hl,hb,hn,ht hn.le⟩
  choose nextCut hnext using step
  let s : ℕ → ℕ := Nat.rec (nextCut 0 0) (fun i n => nextCut (i+1) n)
  refine ⟨s,strictMono_nat_of_lt_succ (fun i => (hnext (i+1) (s i)).1),?_⟩
  rintro (_|i)
  · exact (hnext 0 0).2
  · exact (hnext (i+1) (s i)).2

theorem two_large_diagonal {A B : Set ℕ} (v : Valid A B) {m : ℕ}
    (h : ¬ growth A B =o[atTop] gauge m) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ i, gauge (m+1) (s i) ≤ growth A B (s i)) ∧
      (∀ i, (Real.log (s i))^i < min (side A (s i)) (side B (s i))) ∧
      ∀ k : ℕ, ∀ C : ℝ, ∀ᶠ i in atTop,
        C * (Real.log (s i))^k < min (side A (s i)) (side B (s i)) := by
  obtain ⟨s,hs,hu⟩ := two_large_prescribed v h id (fun _ => 1) (fun _ => 1)
  refine ⟨s,hs,fun i => (hu i).2.1.le,?_,?_⟩
  · intro i
    simpa only [id_eq,one_mul] using (hu i).2.2
  · intro k C
    exact (hs.tendsto_atTop.eventually (dense_cutoffs_force_large_sides v (m+1) k C)).mono
      fun i hi => hi (hu i).2.1.le

theorem two_large_if_not_small {A B : Set ℕ} (v : Valid A B) {m : ℕ}
    (h : ¬ growth A B =o[Filter.atTop] gauge m) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ᶠ i in Filter.atTop, gauge (m+1) (s i) ≤ growth A B (s i)) ∧
      ∀ k : ℕ, ∀ C : ℝ, ∀ᶠ i in Filter.atTop,
        C * (Real.log (s i))^k < min (side A (s i)) (side B (s i)) := by
  obtain ⟨s,hs,hu,_,hl⟩ := two_large_diagonal v h
  exact ⟨s,hs,Eventually.of_forall hu,hl⟩

end Erdos432.Sift
end

/-! ## 55. Subpower functions and power lower bounds -/

section
/-! A diagonal criterion for eventual bounds on all subpower functions. -/

namespace Erdos432.Sift
open Filter

def PowerFloor (h : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ᶠ n in atTop, n ≤ h n ^ d

private theorem escape_sequence {h s : ℕ → ℕ} (hs : StrictMono s)
    (hb : ∀ i : ℕ, h (s i) ^ (i+1) < s i) :
    ∃ u : ℕ → ℕ, SubPower u ∧ ∃ᶠ n in atTop, h n ≤ u n := by
  classical
  let u (n : ℕ) : ℕ := if n ∈ Set.range s then h n else 1
  refine ⟨u, ?_, ?_⟩
  · intro d
    filter_upwards [eventually_ge_atTop (s d), eventually_ge_atTop 1] with n hn h1
    unfold u
    by_cases hr : n ∈ Set.range s
    · rw [if_pos hr]
      obtain ⟨i,rfl⟩ := hr
      have hi := hs.le_iff_le.mp hn
      by_cases hz : h (s i) = 0
      · exact (Nat.pow_le_pow_left (by omega : h (s i) ≤ 1) d).trans (by simpa using h1)
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (show d ≤ i+1 by omega)).trans
          (hb i).le
    · simpa [hr] using h1
  · apply frequently_atTop.mpr
    intro m
    exact ⟨s m,hs.id_le m,by simp [u,Set.mem_range_self]⟩

/-- On an increasing sequence of exceptional indices, keep the values of h.
Putting one elsewhere gives an everywhere defined subpower function. -/
theorem escape_floor {h : ℕ → ℕ} (hh : ¬PowerFloor h) :
    ∃ u : ℕ → ℕ, SubPower u ∧ ∃ᶠ n in atTop, h n ≤ u n := by
  classical
  have step (i m : ℕ) : ∃ n > m, h n ^ (i+1) < n := by
    have hn : ¬ ∀ᶠ n in atTop, n ≤ h n ^ (i+1) := fun he => hh ⟨i+1,he⟩
    obtain ⟨n,hm,he⟩ := frequently_atTop.mp (not_eventually.mp hn) (m+1)
    exact ⟨n,hm,lt_of_not_ge he⟩
  choose pick hp hpow using step
  let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (pick 0 0) (fun i m => pick (i+1) m)
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun i => hp (i+1) (s i)
  have hb (i : ℕ) : h (s i) ^ (i+1) < s i := by
    cases i with
    | zero => exact hpow 0 0
    | succ i => exact hpow (i+1) (s i)
  exact escape_sequence hs hb

theorem below_floor {h u : ℕ → ℕ} (hh : PowerFloor h) (hu : SubPower u) :
    ∀ᶠ n in atTop, u n ≤ h n := by
  obtain ⟨d,hd⟩ := hh
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨n,hn,h2⟩ := (hd.and (eventually_ge_atTop 2)).exists
    rw [pow_zero] at hn
    omega
  filter_upwards [hu d,hd] with n hn hn'
  exact (Nat.pow_le_pow_iff_left hd0).mp (hn.trans hn')

end Erdos432.Sift
end

/-! ## 56. Real versions of the power estimates -/

section
/-!
# Real exponents for counting functions

An eventual power lower bound gives a positive real growth exponent.
The subpower condition forces the logarithmic exponent to tend to zero.
-/

namespace Erdos432.Sift
open Filter

theorem floor_exponent {h : ℕ → ℕ}
    (hh : ∃ d : ℕ, ∀ᶠ n in atTop, n ≤ h n ^ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ δ ≤ (h n : ℝ) := by
  obtain ⟨d,hd⟩ := hh
  have hne : d ≠ 0 := by
    intro he
    obtain ⟨n,hn,hn'⟩ := (hd.and (eventually_ge_atTop 2)).exists
    rw [he, pow_zero] at hn
    omega
  have hp : 0 < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
  refine ⟨(d : ℝ)⁻¹, hp, ?_⟩
  filter_upwards [hd] with n hn
  have he : (n : ℝ) ≤ (h n : ℝ)^d := by exact_mod_cast hn
  exact (Real.rpow_le_rpow (Nat.cast_nonneg n) he hp.le).trans_eq
    (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hne)

theorem small_log {f : ℕ → ℕ} (hs : SubPower f) (hp : ∀ᶠ n in atTop, 1 ≤ f n) :
    Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  filter_upwards [hp, hs (d+1), eventually_ge_atTop 2] with n hfn hn hn'
  have hf : (1 : ℝ) ≤ f n := by exact_mod_cast hfn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  have hu := Real.log_le_log (pow_pos (zero_lt_one.trans_le hf) (d+1))
    (by exact_mod_cast hn : (f n : ℝ)^(d+1) ≤ n)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hf) hlog.le)]
  refine lt_of_le_of_lt ?_ hd
  rw [div_le_div_iff₀ hlog (by positivity), mul_comm, one_mul]
  exact hu

/-- An eventual polynomial lower bound for the ceiling forces a positive
real growth exponent for the unrounded function itself. -/
theorem ceil_floor_exponent {h : ℕ → ℝ}
    (hh : ∃ d : ℕ, ∀ᶠ n in atTop, n ≤ (⌈h n⌉₊ : ℕ)^d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ)^δ ≤ h n := by
  obtain ⟨d,hd⟩ := hh
  have ht : ∀ᶠ n in atTop, ((2 : ℕ) : ℝ) < h n := by
    filter_upwards [hd, eventually_gt_atTop (2^d)] with n hn hn'
    apply Nat.lt_ceil.mp
    exact lt_of_not_ge (fun he => not_le.mpr hn' (hn.trans (Nat.pow_le_pow_left he d)))
  have hf : ∀ᶠ n in atTop, n ≤ ⌊h n⌋₊^(2*d) := by
    filter_upwards [hd, ht] with n hn hn'
    have h2 : 2 ≤ ⌊h n⌋₊ := Nat.le_floor hn'.le
    have hr : ⌈h n⌉₊ ≤ ⌊h n⌋₊^2 :=
      (Nat.ceil_le_floor_add_one _).trans (by nlinarith only [h2])
    rw [pow_mul]
    exact hn.trans (Nat.pow_le_pow_left hr d)
  obtain ⟨δ,hδ,he⟩ := floor_exponent (h := fun n => ⌊h n⌋₊) ⟨2*d,hf⟩
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he, ht] with n hn hn'
  exact hn.trans (Nat.floor_le ((Nat.cast_nonneg _).trans hn'.le))

end Erdos432.Sift
end

/-! ## 57. Upper bounds forced by the sparse grids -/

section
namespace Erdos432.Sift
open Filter Asymptotics

/-- Escape from a proposed bound that dips below every positive power.
The same pair escapes at every constant factor. -/
theorem escape_by_small_grid {h : ℕ → ℕ} (hh : ¬PowerFloor h)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ A B : Set ℕ, Full A B ∧ Valid A B ∧ (∀ᶠ n in atTop, side B n ≤ g n) ∧
      SubPower (sumsetCounting A B) ∧
      (∀ C : ℕ, ∃ᶠ n in atTop, C * h n < sumsetCounting A B n) ∧
      ¬ growth A B =O[atTop] (fun n => (h n : ℝ)) := by
  obtain ⟨u,hu,he⟩ := escape_floor hh
  obtain ⟨A,B,hfull,hv,hb,hs,hbig⟩ := dominate_subpower (fun _ => u) (fun _ => hu) g hg
  have hc (C : ℕ) : ∃ᶠ n in atTop, C * h n < sumsetCounting A B n :=
    (he.and_eventually (hbig 0 C)).mono fun n hn => (Nat.mul_le_mul_left C hn.1).trans_lt hn.2
  refine ⟨A,B,hfull,hv,hb,hs,hc,?_⟩
  intro hO
  obtain ⟨c,hc'⟩ := isBigO_iff.mp hO
  obtain ⟨C,hC⟩ := exists_nat_gt c
  obtain ⟨n,hn,hn'⟩ := ((hc C).and_eventually hc').exists
  rw [Real.norm_of_nonneg (growth_nonneg _ _ _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn'
  have ht : growth A B n ≤ (C:ℝ)*h n := hn'.trans
    (mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg _))
  unfold growth at ht
  exact (not_le.mpr hn) (by exact_mod_cast ht)

theorem power_iff_subpower_upper (h : ℕ → ℕ) (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    PowerFloor h ↔ ∀ A B : Set ℕ, Full A B → (∀ᶠ n in atTop, side B n ≤ g n) →
      SubPower (sumsetCounting A B) → growth A B =O[atTop] (fun n => (h n : ℝ)) := by
  constructor
  · intro hp A B _ _ hs
    exact norm_comp (growth_nonneg A B)
      ((below_floor hp hs).mono fun _ hn => Nat.cast_le.mpr hn)
  · intro hu
    by_contra hh
    obtain ⟨A,B,hf,_,hb,hs,_,he⟩ := escape_by_small_grid hh g hg
    exact he (hu _ _ hf hb hs)

theorem upper_power {h : ℕ → ℕ} (hu : Upper (fun n => (h n : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^δ ≤ (h n:ℝ) := by
  apply floor_exponent
  apply (power_iff_subpower_upper h (fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop).mpr
  exact fun A B hf _ _ => hu A B hf.valid

/-- Exact universal upper bounds on the family of grids with subpower
counts. The upper restriction on the second summand is arbitrary. -/
theorem sharp_floor (h : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 ≤ h n)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    (∀ A B : Set ℕ, Full A B → (∀ᶠ n in atTop, side B n ≤ g n) →
      SubPower (sumsetCounting A B) → growth A B =O[atTop] h) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^δ ≤ h n := by
  constructor
  · intro hu
    apply ceil_floor_exponent
    apply (power_iff_subpower_upper (fun n => ⌈h n⌉₊) g hg).mpr
    intro A B hf hb hs
    exact (hu A B hf hb hs).trans (IsBigO.of_bound 1 (by
      filter_upwards [hp] with n hn
      rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (Nat.cast_nonneg _),one_mul]
      exact Nat.le_ceil _))
  · rintro ⟨δ,hδ,hd⟩ A B _ _ hs
    obtain ⟨d,hd'⟩ := exists_nat_gt (1/δ)
    have he : 1 < δ * d := by rwa [div_lt_iff₀ hδ,mul_comm] at hd'
    have hn : d ≠ 0 := by
      intro h0
      norm_num [h0] at he
    apply norm_comp (growth_nonneg A B)
    filter_upwards [hs d,hd,eventually_ge_atTop 1] with n hu hL h1
    refine le_trans ?_ hL
    apply (pow_le_pow_iff_left₀ (growth_nonneg _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hn).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    refine le_trans (b := (n:ℝ)) ?_ ?_
    · unfold growth
      exact_mod_cast hu
    · simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : (1:ℝ) ≤ n) he.le)

/-- For the original unrestricted problem this implication is unconditional. -/
theorem universal_floor (h : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 ≤ h n) (hu : Upper h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^δ ≤ h n := by
  apply (sharp_floor h hp (fun n => (n : ℝ)) tendsto_natCast_atTop_atTop).mp
  exact fun A B hf _ _ => hu A B hf.valid

theorem greatest_requires_power (A B : Set ℕ)
    (h : ∀ C D, Valid C D → growth C D =O[atTop] growth A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^δ ≤ growth A B n :=
  universal_floor _ (Eventually.of_forall (growth_nonneg _ _)) h

end Erdos432.Sift
end


/-! ## Public theorem audit -/

end

/-! ## Erdos432Bounds -/

section

/-!
# Quantitative bounds for infinite coprime sumsets
Independent results toward Erdős problem 432. This module includes neither
the analytic inverse sieve nor a classification of attainable growth orders.
All results below use the pairwise condition on distinct sum values.
-/

/-! ## Basic -/

section

namespace Erdos432.Split
open Finset

noncomputable def good (p : ℕ) (U : Finset ℕ) : Finset (ZMod p) := by
  classical
  exact (U.image (fun x : ℕ => (x : ZMod p))).filter fun r =>
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ (x : ZMod p) = r ∧ (y : ZMod p) = r

noncomputable def bias (p : ℕ) (U : Finset ℕ) (x : ℕ) : ℝ :=
  (if (x : ZMod p) ∈ good p U then (1 : ℝ) else 0) - ((good p U).card : ℝ) / p

theorem bias_abs (p : ℕ) (hp : p.Prime) (U : Finset ℕ) (x : ℕ) : |bias p U x| ≤ 1 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h : ((good p U).card : ℝ) / p ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (card_le_univ (good p U)).trans_eq (ZMod.card p)
  have h' : 0 ≤ ((good p U).card : ℝ) / p := by positivity
  unfold bias
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem bias_sum (p : ℕ) (hp : p.Prime) (U : Finset ℕ) :
    (U.card : ℝ) * (1 - ((good p U).card : ℝ) / p) - p ≤ ∑ x ∈ U, bias p U x := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let V := U.filter fun x : ℕ => (x : ZMod p) ∉ good p U
  have hcard : V.card ≤ p := by
    rw [← ZMod.card p, ← card_univ]
    apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) (fun _ _ => mem_univ _)
    intro x hx y hy e
    obtain ⟨hx, hnx⟩ := mem_filter.mp hx
    by_contra h
    exact hnx (mem_filter.mpr ⟨mem_image.mpr ⟨x, hx, rfl⟩,
      x, hx, y, (mem_filter.mp hy).1, h, rfl, e.symm⟩)
  have eq : ∑ x ∈ U, (1 - ((good p U).card : ℝ) / p - bias p U x) = (V.card : ℝ) := by
    calc
      _ = ∑ x ∈ U, if (x : ZMod p) ∉ good p U then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        by_cases h : (x : ZMod p) ∈ good p U <;> simp [h, bias]
      _ = _ := by rw [← sum_filter]; simp [V]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at eq
  linarith [show (V.card : ℝ) ≤ p by exact_mod_cast hcard]

private noncomputable def localBias (p : ℕ) (U : Finset ℕ) (r : ZMod p) : ℝ :=
  (if r ∈ good p U then (1 : ℝ) else 0) - ((good p U).card : ℝ) / p

private theorem mean_zero (p : ℕ) [NeZero p] (U : Finset ℕ) :
    ∑ r : ZMod p, localBias p U r = 0 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  unfold localBias
  rw [sum_sub_distrib, sum_ite_mem]
  simp only [univ_inter, sum_const, nsmul_eq_mul, mul_one, card_univ, ZMod.card]
  field_simp

private theorem full_block (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (U : Finset ℕ) (a : ℕ) :
    (∑ x ∈ Ico a (a+p*q), bias p U x * bias q U x) = 0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hne)
  let f (r : ZMod p × ZMod q) := localBias p U r.1 * localBias q U r.2
  calc
    _ = ∑ r : ZMod p × ZMod q, f r := by
      refine sum_bij (fun x _ => e (x : ZMod (p*q))) (fun _ _ => mem_univ _)
        ?_ ?_ ?_
      · intro x hx y hy he
        have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mp (e.injective he)
        apply he'.eq_of_abs_lt
        obtain ⟨_, _⟩ := mem_Ico.mp hx
        obtain ⟨_, _⟩ := mem_Ico.mp hy
        rw [abs_lt]
        constructor <;> omega
      · intro r _
        let y := e.symm r - (a : ZMod (p*q))
        refine ⟨a + y.val, mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left y.val_lt a⟩, ?_⟩
        dsimp only
        rw [Nat.cast_add, ZMod.natCast_zmod_val, show (a : ZMod (p*q)) + y = e.symm r
          by unfold y; abel, e.apply_symm_apply]
      · intro x _
        dsimp only
        rw [map_natCast]
        rfl
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [f, ← mul_sum, mean_zero, mul_zero, sum_const_zero]

theorem bias_cross (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (U : Finset ℕ) (a H : ℕ) :
    (∑ x ∈ Ico a (a+H), bias p U x * bias q U x) ≤ (p : ℝ) * q := by
  let f (x : ℕ) := bias p U x * bias q U x
  have h : 0 < p*q := Nat.mul_pos hp.pos hq.pos
  change (∑ x ∈ Ico a (a+H), f x) ≤ _
  induction H using Nat.strong_induction_on generalizing a with
  | h H ih =>
    by_cases ht : H < p*q
    · have hle := sum_le_card_nsmul (Ico a (a+H)) f 1 (by
        intro x _
        apply (le_abs_self _).trans
        unfold f
        rw [abs_mul]
        exact (mul_le_mul (bias_abs p hp U x) (bias_abs q hq U x)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      simp only [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one] at hle
      exact hle.trans (by exact_mod_cast ht.le)
    · rw [← sum_Ico_consecutive f (show a ≤ a + p*q by omega)
          (show a + p*q ≤ a + H by omega),
          show ∑ x ∈ Ico a (a+p*q), f x = 0 from full_block p q hp hq hne U a, zero_add]
      have hi := ih (H-p*q) (by omega) (a+p*q)
      rwa [show a+p*q+(H-p*q) = a+H by omega] at hi

end Erdos432.Split

end

/-! ## Sieve -/

section

/-!
# A second moment bound for repeated root classes

The interval may start arbitrarily far from zero. The only distribution estimates
used here are the complete-period calculations for a single prime and for two
distinct primes in Basic.
-/

namespace Erdos432.Split

open Finset

private theorem square_sum_upper (P I : Finset ℕ) (f : ℕ → ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B)
    (hf : ∀ p ∈ P, ∀ x ∈ I, |f p x| ≤ 1)
    (hc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (∑ x ∈ I, f p x * f q x) ≤ B) :
    (∑ x ∈ I, (∑ p ∈ P, f p x) ^ 2) ≤
      (I.card : ℝ) * P.card + B * (P.card : ℝ)^2 := by
  have he (x : ℕ) :
      (∑ p ∈ P, f p x)^2 = ∑ p ∈ P, ∑ q ∈ P, f p x * f q x := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  have hpair (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      (∑ x ∈ I, f p x * f q x) ≤ (if p = q then (I.card : ℝ) else 0) + B := by
    by_cases h : p = q
    · subst q
      rw [if_pos rfl]
      have hs : (∑ x ∈ I, f p x * f p x) ≤ ∑ _ ∈ I, (1 : ℝ) := by
        apply sum_le_sum
        intro x hx
        have ht := abs_le.mp (hf p hp x hx)
        nlinarith [ht.1, ht.2]
      exact (show (∑ x ∈ I, f p x * f p x) ≤ (I.card : ℝ) by
        simpa using hs).trans (le_add_of_nonneg_right hB)
    · rw [if_neg h, zero_add]
      exact hc p hp q hq h
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ P, ((I.card : ℝ) + P.card * B) := by
      apply sum_le_sum
      intro p hp
      rw [sum_comm]
      have hs := sum_le_sum (s := P) (hpair p hp)
      simpa [sum_add_distrib, hp] using hs
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private theorem prime_count_bound (n m k s : ℝ) (hn : 1000000 ≤ n)
    (hm : n^49 ≤ m) (hk : 0 ≤ k) (hs : k * (m / 20) ≤ s)
    (hcs : s^2 ≤ m * (n^50 * k + n^38 * k^2)) : 2 * k ≤ n^2 := by
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h38 : n^38 ≤ m / 800 := by
    have h39 : n^39 ≤ m := (pow_le_pow_right₀ hn1 (show 39 ≤ 49 by decide)).trans hm
    have h800 : 800 * n^38 ≤ n^39 := by
      rw [show (39 : ℕ) = 38 + 1 by decide, pow_succ n 38, mul_comm (n ^ 38) n]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h50 : n^50 ≤ n * m := by
    rw [show (50 : ℕ) = 49 + 1 by decide, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hm hn0.le
  have h : (k * (m / 20))^2 ≤ m * (n * m * k + m / 800 * k^2) := by
    calc
      _ ≤ s^2 := pow_le_pow_left₀ (by positivity) hs 2
      _ ≤ m * (n^50 * k + n^38 * k^2) := hcs
      _ ≤ _ := by gcongr
  have hK : k ≤ 800 * n := by
    apply le_of_not_gt
    intro hgt
    have hpos : 0 < k * m^2 * (k - 800 * n) :=
      mul_pos (mul_pos (by linarith) (by positivity)) (sub_pos.mpr hgt)
    linarith only [hpos, h]
  nlinarith only [hn, hK]

private theorem bias_lower (n : ℝ) (hn : 1000000 ≤ n) (m p r : ℝ)
    (hm : n^49 ≤ m) (hp : 0 < p) (hp' : p ≤ n^19)
    (hr : 10 * r ≤ 9 * p) :
    m / 20 ≤ m * (1 - r / p) - p := by
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have h20 : n^20 ≤ m := (pow_le_pow_right₀ hn1 (show 20 ≤ 49 by decide)).trans hm
  have h19 : 20 * n^19 ≤ n^20 := by
    rw [show (20 : ℕ) = 19 + 1 by decide, pow_succ n 19, mul_comm (n ^ 19) n]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hfrac : r / p ≤ 9 / 10 := by
    rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 10)]
    linarith
  linarith only [mul_le_mul_of_nonneg_left hfrac hm0, hp', h19, h20]

/-- At most half of n² distinct primes up to n¹⁹ have at most 90% of their
residues containing two or more points of U. -/
theorem sparse_bad (n : ℕ) (hn : 1000000 ≤ n) (U : Finset ℕ) (a : ℕ)
    (hu : n^49 ≤ U.card) (hi : U ⊆ Ico a (a + n^50)) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ n^19 ∧ 10 * (good p U).card ≤ 9 * p) :
    2 * P.card ≤ n^2 := by
  let F := fun x => ∑ p ∈ P, bias p U x
  have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hu' : (n : ℝ)^49 ≤ U.card := by exact_mod_cast hu
  have hlow : (P.card : ℝ) * (U.card / 20 : ℝ) ≤ ∑ x ∈ U, F x := by
    unfold F
    rw [sum_comm]
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp'
    obtain ⟨hpr, hpn, hpg⟩ := hp p hp'
    refine le_trans ?_ (bias_sum p hpr U)
    exact bias_lower n hn' U.card p (good p U).card hu'
      (by exact_mod_cast hpr.pos) (by exact_mod_cast hpn) (by exact_mod_cast hpg)
  have hhigh : (∑ x ∈ Ico a (a + n^50), F x^2) ≤
      (n : ℝ)^50 * P.card + (n : ℝ)^38 * (P.card : ℝ)^2 := by
    have hcard : (Ico a (a + n^50)).card = n^50 := by simp [Nat.card_Ico]
    have hbound := square_sum_upper P (Ico a (a + n^50))
      (fun p => bias p U) ((n : ℝ)^38) (by positivity)
      (fun p hp' x _ => bias_abs p (hp p hp').1 U x)
    rw [hcard, Nat.cast_pow] at hbound
    apply hbound
    intro p hp' q hq' hne
    refine le_trans (bias_cross p q (hp p hp').1 (hp q hq').1 hne U a (n^50)) ?_
    rw [show (38 : ℕ) = 19 + 19 by decide, pow_add]
    exact mul_le_mul (by exact_mod_cast (hp p hp').2.1)
      (by exact_mod_cast (hp q hq').2.1) (by positivity) (by positivity)
  have hcs : (∑ x ∈ U, F x)^2 ≤ (U.card : ℝ) * ∑ x ∈ U, F x^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) F
  have hsub : (∑ x ∈ U, F x^2) ≤ ∑ x ∈ Ico a (a + n^50), F x^2 :=
    sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => sq_nonneg (F x))
  have hmain := prime_count_bound n U.card P.card (∑ x ∈ U, F x)
    hn' hu' (by positivity) hlow
    (hcs.trans (mul_le_mul_of_nonneg_left (hsub.trans hhigh) (by positivity)))
  exact_mod_cast hmain

end Erdos432.Split

end

/-! ## Local -/

section

/-!
For odd primes, count the solutions of a split affine conic outside two sets
of excluded root classes. The parameter skips zero and each coordinate map
has at most two preimages. No condition on the constant term is needed.
-/

namespace Erdos432.Split

open Finset

private theorem preimages {p : ℕ} [Fact p.Prime]
    (D T : Finset (ZMod p)) (f g c : ZMod p → ZMod p)
    (h : ∀ z ∈ D, (z + g (f z)) ^ 2 = c (f z)) :
    (D.filter (fun z => f z ∈ T)).card ≤ 2 * T.card := by
  apply card_le_mul_card_image_of_maps_to (f := f) (fun _ hz => (mem_filter.mp hz).2)
  intro b _
  let B := (D.filter (fun z => f z ∈ T)).filter (fun z => f z = b)
  change B.card ≤ 2
  have he : ∀ z ∈ B, (z + g b) ^ 2 = c b := by
    intro z hz
    obtain ⟨hz', hz''⟩ := mem_filter.mp hz
    simpa only [hz''] using h z (mem_filter.mp hz').1
  rcases B.eq_empty_or_nonempty with hB | ⟨w, hw⟩
  · simp [hB]
  have hsub : B ⊆ {w, -w - 2 * g b} := by
    intro z hz
    rw [mem_insert, mem_singleton]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he z hz).trans (he w hw).symm) with heq | heq
    · exact Or.inl (add_right_cancel heq)
    · right
      calc z = (z + g b) - g b := by ring
           _ = -w - 2 * g b := by rw [heq]; ring
  exact (card_le_card hsub).trans card_le_two

/-- Dense root classes on both sides meet every split conic of this form. -/
theorem meet {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (R S : Finset (ZMod p)) (_hr : p < 2 * R.card) (_hs : p < 2 * S.card)
    (ht : 3 * p + 1 < 2 * R.card + 2 * S.card)
    (u k : ZMod p) (hu : u ≠ 0) :
    ∃ r ∈ R, ∃ s ∈ S, r ^ 2 - u ^ 2 * s ^ 2 = k := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  let D := (univ : Finset (ZMod p)).erase 0
  let r := fun z : ZMod p => (z + k / z) / 2
  let s := fun z : ZMod p => (k / z - z) / (2 * u)
  have he : ∀ z ∈ D, r z ^ 2 - u ^ 2 * s z ^ 2 = k := by
    intro z hz
    have hz0 := (mem_erase.mp hz).1
    dsimp [r, s]
    field_simp
    ring
  have hR := preimages D Rᶜ r (fun a => -a) (fun a => a ^ 2 - k) (by
    intro z hz
    have hz0 := (mem_erase.mp hz).1
    dsimp [r]
    field_simp
    ring)
  have hS := preimages D Sᶜ s (fun a => u * a) (fun a => k + u ^ 2 * a ^ 2) (by
    intro z hz
    have hz0 := (mem_erase.mp hz).1
    dsimp [s]
    field_simp
    ring)
  by_contra hnone
  have hcover : D ⊆ D.filter (fun z => r z ∈ Rᶜ) ∪ D.filter (fun z => s z ∈ Sᶜ) := by
    intro z hz
    by_cases hrz : r z ∈ R
    · have hsz : s z ∉ S := fun hsz => hnone ⟨r z, hrz, s z, hsz, he z hz⟩
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hz, mem_compl.mpr hsz⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hz, mem_compl.mpr hrz⟩))
  have hc := ((card_le_card hcover).trans (card_union_le _ _)).trans (Nat.add_le_add hR hS)
  have hD : D.card + 1 = p :=
    (card_erase_add_one (mem_univ _)).trans (card_univ.trans (ZMod.card p))
  rw [card_compl, card_compl, ZMod.card] at hc
  have hr' := R.card_le_univ.trans_eq (ZMod.card p)
  have hs' := S.card_le_univ.trans_eq (ZMod.card p)
  omega

end Erdos432.Split

end

/-! ## QBounds -/

section

namespace Erdos432.Split

def Q (n : ℕ) (M : ℤ) (i : ℕ) := (4*M*((n:ℤ)^8+i)^2-1).natAbs

theorem Q_bounds (n : ℕ) (hn : 1000000 ≤ n) (M : ℤ) (hm : M ≠ 0) (hb : M.natAbs ≤ n) (i : ℕ) (hi : i < n^3) :
    n^16 ≤ Q n M i ∧ Q n M i ≤ n^19 := by
  have hn0 : 0 < n := by omega
  let A := 4 * M * ((n:ℤ)^8 + i)^2
  have ha : A.natAbs = 4 * M.natAbs * (n^8 + i)^2 := by
    unfold A
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, ← Nat.cast_pow,
        ← Nat.cast_add, Int.natAbs_ofNat]
    rfl
  have hlo : 4 * n^16 ≤ A.natAbs := by
    rw [ha]
    calc 4 * n^16 = 4 * 1 * (n^8)^2 := by ring
         _ ≤ _ := by
           have hm' : 1 ≤ M.natAbs := Int.natAbs_pos.mpr hm
           gcongr
           omega
  have hup : A.natAbs ≤ 16 * n^17 := by
    have hi' : i ≤ n^8 := hi.le.trans (Nat.pow_le_pow_right hn0 (by decide))
    rw [ha]
    calc 4 * M.natAbs * (n^8 + i)^2 ≤ 4 * n * (n^8 + n^8)^2 := by gcongr
         _ = 16 * n^17 := by ring
  have hgap : 17 * n^17 ≤ n^19 := by
    have h17 : 17 ≤ n^2 :=
      (show 17 ≤ n by omega).trans (by simpa using Nat.pow_le_pow_right hn0 (show 1 ≤ 2 by decide))
    calc 17 * n^17 ≤ n^2 * n^17 := Nat.mul_le_mul_right _ h17
         _ = _ := by ring
  have h16 : 0 < n^16 := by positivity
  have h17 : 0 < n^17 := by positivity
  change n^16 ≤ (A-1).natAbs ∧ (A-1).natAbs ≤ n^19
  omega

private theorem Q_identity (n : ℕ) (M : ℤ) (i q : ℕ) (h : q ∣ Q n M i) :
    (M : ZMod q) * (2 * ((n^8+i : ℕ) : ZMod q))^2 = 1 := by
  have ht : ((4*M*((n:ℤ)^8+i)^2-1 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  push_cast at ht ⊢
  rw [sub_eq_zero] at ht
  rw [← ht]
  ring

theorem Q_prime (n : ℕ) (M : ℤ) (i p : ℕ) (hp : p.Prime) (hd : p ∣ Q n M i) :
    2 < p ∧ ∃ t : ZMod p, (M : ZMod p) * t^2 = 1 := by
  have h := Q_identity n M i p hd
  refine ⟨lt_of_le_of_ne hp.two_le ?_, _, h⟩
  rintro rfl
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2] at h

theorem Q_mod (n : ℕ) (M : ℤ) (i j p k : ℕ) (hp : p.Prime) (hi : p^k ∣ Q n M i) (hj : p^k ∣ Q n M j) :
    i ≡ j [MOD p^k] ∨ (n^8+i)+(n^8+j) ≡ 0 [MOD p^k] := by
  by_cases hk : k = 0
  · simp [hk, Nat.ModEq, Nat.mod_one]
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p^k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let x : ZMod (p^k) := ((n^8+i : ℕ) : ZMod (p^k))
  let y : ZMod (p^k) := ((n^8+j : ℕ) : ZMod (p^k))
  have hx : (M : ZMod (p^k)) * (2*x)^2 = 1 := Q_identity n M i _ hi
  have hy : (M : ZMod (p^k)) * (2*y)^2 = 1 := Q_identity n M j _ hj
  have hprod : (x-y) * (x+y) = 0 := by
    calc (x-y) * (x+y) =
        ((M : ZMod (p^k)) * (2*y)^2) * x^2 - (M * (2*x)^2) * y^2 := by rw [hx, hy]; ring
      _ = 0 := by ring
  let f := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
  have hunit : ∀ a : ZMod (p^k), f a ≠ 0 → IsUnit a := by
    intro a h
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
    apply hp.coprime_pow_of_not_dvd
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, ← map_natCast f, ZMod.natCast_zmod_val]
    exact h
  by_cases h : f (x+y) = 0
  · have h' : f (x-y) ≠ 0 := by
      intro hz
      have ht : f (2*x) = 0 := by
        rw [show 2*x = (x-y)+(x+y) by ring, map_add, hz, h, add_zero]
      have hf := congrArg f hx
      simp [ht] at hf
    have he := (hunit _ h').mul_right_eq_zero.mp hprod
    right
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, Nat.cast_add]
    exact he
  · have he := sub_eq_zero.mp ((hunit _ h).mul_left_eq_zero.mp hprod)
    left
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n^8))
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)

end Erdos432.Split

end

/-! ## Primes -/

section

open Finset

namespace Erdos432.Split

/-!
For each prime power there are at most two admissible residues.
Tag a solution by the quotient and by which residue it occupies.
-/
private theorem count_power (n T : ℕ) (M : ℤ) (p k : ℕ) (hp : p.Prime) :
    ((range T).filter (fun i => p^k ∣ Q n M i)).card ≤ 2*(T/p^k+1) := by
  let S := (range T).filter (fun i => p^k ∣ Q n M i)
  change S.card ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨j,hj⟩ := hS
    let tag (i : ℕ) := decide (i % p^k = j % p^k)
    let f (i : ℕ) := (tag i, i / p^k)
    let U := (univ : Finset Bool) ×ˢ range (T/p^k+1)
    have lands : ∀ i ∈ S, f i ∈ U := by
      intro i hi
      exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))⟩
    have inj : Set.InjOn f ↑S := by
      intro i hi l hl h
      have hq : i / p^k = l / p^k := congrArg Prod.snd h
      have ht : tag i = tag l := congrArg Prod.fst h
      have hs : (i ≡ j [MOD p^k]) ↔ (l ≡ j [MOD p^k]) := by
        simpa only [tag, Nat.ModEq, decide_eq_decide] using ht
      have hr : i ≡ l [MOD p^k] := by
        by_cases hij : i ≡ j [MOD p^k]
        · exact hij.trans (hs.mp hij).symm
        have hlj : ¬ l ≡ j [MOD p^k] := mt hs.mpr hij
        have hd := (mem_filter.mp hj).2
        have h1 := (Q_mod n M i j p k hp (mem_filter.mp hi).2 hd).resolve_left hij
        have h2 := (Q_mod n M l j p k hp (mem_filter.mp hl).2 hd).resolve_left hlj
        exact Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ (h1.trans h2.symm))
      change i % p^k = l % p^k at hr
      exact (Nat.mod_add_div i (p^k)).symm.trans (by rw [hr,hq,Nat.mod_add_div])
    have hc : S.card ≤ U.card := card_le_card_of_injOn f lands inj
    simpa only [U,card_product,card_univ,Fintype.card_bool,card_range] using hc
  · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
    exact Nat.zero_le _

/-- Count a valuation by the number of positive exponents up to a uniform bound. -/
private theorem valuation_count {p N A : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hNA : N ≤ A) :
    N.factorization p =
      ∑ k ∈ Ico 1 (Nat.log p A + 1), if p^k ∣ N then 1 else 0 := by
  have hmax : N.factorization p ≤ Nat.log p A := by
    apply Nat.le_log_of_pow_le hp.one_lt
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
      ((hp.pow_dvd_iff_le_factorization hN).mpr le_rfl)).trans hNA
  have hset : (Ico 1 (Nat.log p A + 1)).filter (fun k => p^k ∣ N) =
      Icc 1 (N.factorization p) := by
    ext k
    simp only [mem_filter, mem_Ico, mem_Icc, hp.pow_dvd_iff_le_factorization hN]
    omega
  rw [← card_filter,hset,Nat.card_Icc]
  omega

/-- The total valuation has two factorial terms and a two-root endpoint cost. -/
private theorem valuation_budget (n T A : ℕ) (M : ℤ) (p : ℕ) (hp : p.Prime)
    (hTA : T ≤ A) (h0 : ∀ i ∈ range T, Q n M i ≠ 0)
    (hA : ∀ i ∈ range T, Q n M i ≤ A) :
    (∑ i ∈ range T, (Q n M i).factorization p) ≤
      2*(T.factorial.factorization p + Nat.log p A) := by
  let K := Nat.log p A
  have hK : Nat.log p T < K + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hTA)
  letI : Fact p.Prime := ⟨hp⟩
  calc
    _ = ∑ i ∈ range T, ∑ k ∈ Ico 1 (K+1), if p^k ∣ Q n M i then 1 else 0 :=
      sum_congr rfl fun i hi => valuation_count hp (h0 i hi) (hA i hi)
    _ = ∑ k ∈ Ico 1 (K+1), ((range T).filter (fun i => p^k ∣ Q n M i)).card := by
      rw [sum_comm]
      simp only [card_filter]
    _ ≤ ∑ k ∈ Ico 1 (K+1), 2*(T/p^k+1) :=
      sum_le_sum fun k _ => count_power n T M p k hp
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one,Nat.card_Ico,
        Nat.add_sub_cancel, Nat.factorization_def T.factorial hp, padicValNat_factorial hK]

/-- Extend a prime factorization product by factors with exponent zero. -/
private theorem extend_factors (N : ℕ) (hN : N ≠ 0) (S : Finset ℕ)
    (h : N.primeFactors ⊆ S) :
    N = ∏ p ∈ S, p ^ N.factorization p := by
  have he : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
    Nat.factorization_prod_pow_eq_self hN
  refine he.symm.trans (prod_subset h ?_)
  intro p _ hp
  have hz : N.factorization p = 0 := by
    by_cases hpr : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        hp (Nat.mem_primeFactors.mpr ⟨hpr,hd,hN⟩))
    · exact Nat.factorization_eq_zero_of_non_prime _ hpr
  rw [hz,pow_zero]

private theorem partial_factors (N : ℕ) (hN : N ≠ 0) (S : Finset ℕ) :
    (∏ p ∈ S, p ^ N.factorization p) ≤ N := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
  have hh := prod_dvd_prod_of_subset S (S ∪ N.primeFactors)
    (fun p => p ^ N.factorization p) subset_union_left
  exact hh.trans (dvd_of_eq (extend_factors N hN _ subset_union_right).symm)

private def primeSet (n T : ℕ) (M : ℤ) :=
  (range T).biUnion (fun i => (Q n M i).primeFactors)

private theorem product_budget (n T A : ℕ) (M : ℤ)
    (hpos : A ≠ 0) (hTA : T ≤ A) (h0 : ∀ i ∈ range T, Q n M i ≠ 0)
    (hA : ∀ i ∈ range T, Q n M i ≤ A) :
    (∏ i ∈ range T, Q n M i) ≤ T.factorial^2 * (A^2)^(primeSet n T M).card := by
  let S := primeSet n T M
  have hsub : ∀ i ∈ range T, (Q n M i).primeFactors ⊆ S := by
    intro i hi p hp
    exact mem_biUnion.mpr ⟨i,hi,hp⟩
  calc
    _ = ∏ i ∈ range T, ∏ p ∈ S, p ^ (Q n M i).factorization p :=
      prod_congr rfl fun i hi => extend_factors _ (h0 i hi) S (hsub i hi)
    _ = ∏ p ∈ S, p ^ (∑ i ∈ range T, (Q n M i).factorization p) := by
      rw [prod_comm]
      exact prod_congr rfl fun p _ => prod_pow_eq_pow_sum _ _ p
    _ ≤ ∏ p ∈ S, (p ^ T.factorial.factorization p)^2 * A^2 := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      have hpr := (Nat.mem_primeFactors.mp hi).1
      refine (Nat.pow_le_pow_right hpr.pos (valuation_budget n T A M p hpr hTA h0 hA)).trans ?_
      rw [Nat.mul_comm 2, pow_mul,pow_add,mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self p hpos) _)
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_pow,prod_const]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (partial_factors _ (Nat.factorial_ne_zero _) _) _)

private theorem exponent_gap (n s : ℕ) (hn : 1000000 ≤ n)
    (h : (n^16)^(n^3) ≤ (n^3).factorial^2 * ((n^19)^2)^s) : n^2 < s := by
  have h1 : 1 < n := by omega
  have hi := h.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.factorial_le_pow (n^3)) 2))
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    Nat.pow_le_pow_iff_right h1] at hi
  have h2 : 10*n^2 ≤ n^3 := by
    rw [pow_succ n 2,mul_comm 10]
    exact Nat.mul_le_mul_left _ (by omega)
  have h3 := Nat.one_le_pow 2 n (show 0 < n by omega)
  omega

/-- Many distinct odd primes at which the specified integer has a reciprocal square.
The only size restrictions on the integer are nonvanishing and the stated bound. -/
theorem many_split (n : ℕ) (hn : 1000000 ≤ n) (M : ℤ) (hm : M ≠ 0)
    (hb : M.natAbs ≤ n) :
    ∃ P : Finset ℕ, n^2 < P.card ∧
      ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ n^19 ∧ ∃ t : ZMod p, (M : ZMod p) * t^2 = 1 := by
  have hpos : 0 < n := by omega
  have hlo : ∀ i ∈ range (n^3), n^16 ≤ Q n M i :=
    fun i hi => (Q_bounds n hn M hm hb i (mem_range.mp hi)).1
  have hhi : ∀ i ∈ range (n^3), Q n M i ≤ n^19 :=
    fun i hi => (Q_bounds n hn M hm hb i (mem_range.mp hi)).2
  have h0 : ∀ i ∈ range (n^3), Q n M i ≠ 0 :=
    fun i hi => (lt_of_lt_of_le (pow_pos hpos _) (hlo i hi)).ne'
  refine ⟨primeSet n (n^3) M, exponent_gap n _ hn ?_, ?_⟩
  · have hl := prod_le_prod (s := range (n^3)) (f := fun _ => n^16)
      (fun _ _ => Nat.zero_le _) hlo
    rw [prod_const,card_range] at hl
    exact hl.trans (product_budget n (n^3) (n^19) M (pow_pos hpos _).ne'
      (Nat.pow_le_pow_right hpos (by decide)) h0 hhi)
  · intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hlt,hs⟩ := Q_prime n M i p hpr hd
    exact ⟨hpr,hlt,(Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans (hhi i hi),hs⟩

end Erdos432.Split

end

/-! ## Roots -/

section

/-!
Passing from a quadratic population to a set of roots in a short interval.
The constant term cancels in a difference, so its size is unrestricted.
-/

namespace Erdos432.Split
open Finset

theorem roots (n : ℕ) (hn : 1000000 ≤ n) (A : Set ℕ) (m J d : ℤ)
    (hm : m ≠ 0) (hd : d ≠ 0) (hb : m.natAbs ≤ n)
    (F : Finset ℕ) (hf : n^49 ≤ F.card)
    (hsub : ∀ x ∈ F, x ∈ A ∧ x < n^99 ∧ ∃ r : ℤ, m * x + J = d * r^2) :
    ∃ (U : Finset ℕ) (a : ℕ), n^49 ≤ U.card ∧ U ⊆ Finset.Ico a (a+n^50) ∧
      (∀ r ∈ U, ∃ x ∈ A, m * (x : ℤ) + J = d * (r : ℤ)^2) := by
  have hn0 : 0 < n := by omega
  have hroot : ∀ x : ℕ, ∃ r : ℕ, x ∈ F → m * (x : ℤ) + J = d * (r : ℤ)^2 := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨r, hr⟩ := (hsub x hx).2.2
      exact ⟨r.natAbs, fun _ => by rw [Int.natAbs_pow_two, hr]⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  obtain ⟨f, heq⟩ := Classical.axiomOfChoice hroot
  have hinj : Set.InjOn f ↑F := by
    intro x hx y hy h
    have hxy : m * (x : ℤ) + J = m * (y : ℤ) + J := by rw [heq x hx, heq y hy, h]
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hm (add_right_cancel hxy))
  let U := F.image f
  have hcard : n^49 ≤ U.card := hf.trans_eq (card_image_iff.mpr hinj).symm
  have hU : U.Nonempty := card_pos.mp ((pow_pos hn0 49).trans_le hcard)
  let a := U.min' hU
  have ha : a ∈ U := U.min'_mem hU
  have hrep : ∀ r ∈ U, ∃ x ∈ A, x < n^99 ∧ m * (x : ℤ) + J = d * (r : ℤ)^2 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    exact ⟨x, (hsub x hx).1, (hsub x hx).2.1, heq x hx⟩
  refine ⟨U, a, hcard, ?_, ?_⟩
  · intro r hr
    refine mem_Ico.mpr ⟨U.min'_le r hr, ?_⟩
    obtain ⟨x, _, hx, hex⟩ := hrep r hr
    obtain ⟨y, _, hy, hey⟩ := hrep a ha
    have diff : d * ((r : ℤ)^2 - (a : ℤ)^2) = m * ((x : ℤ) - y) := by
      rw [mul_sub, ← hex, ← hey]
      ring
    have hxy : ((x : ℤ) - y).natAbs < n^99 := by omega
    have hsmall : ((r : ℤ)^2 - (a : ℤ)^2).natAbs < n^100 := by
      calc
        _ ≤ d.natAbs * ((r : ℤ)^2 - (a : ℤ)^2).natAbs :=
          Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd)
        _ = m.natAbs * ((x : ℤ) - y).natAbs := by
          rw [← Int.natAbs_mul, diff, Int.natAbs_mul]
        _ ≤ n * ((x : ℤ) - y).natAbs := Nat.mul_le_mul_right _ hb
        _ < n * n^99 := Nat.mul_lt_mul_of_pos_left hxy hn0
        _ = _ := by ring
    by_contra! hlarge
    have hlow : a^2 + n^100 ≤ r^2 := by
      calc
        _ ≤ a^2 + n^100 + 2*a*n^50 := Nat.le_add_right _ _
        _ = (a+n^50)^2 := by ring
        _ ≤ _ := Nat.pow_le_pow_left hlarge 2
    rw [← Nat.cast_pow, ← Nat.cast_pow] at hsmall
    omega
  · intro r hr
    obtain ⟨x, hx, _, h⟩ := hrep r hr
    exact ⟨x, hx, h⟩

end Erdos432.Split

end

/-! ## Obstruction -/

section

/-!
# Excluding two large populations on quadratic progressions
This result uses only pairwise coprimality of the distinct values in A+B.
-/

namespace Erdos432.Split

open Finset
open scoped Pointwise

/-- One odd prime both splits the conic and has many repeated root classes. -/
theorem find_prime (n : ℕ) (hn : 1000000 ≤ n)
    (M : ℤ) (hm : M ≠ 0) (hb : M.natAbs ≤ n)
    (U V : Finset ℕ) (a b : ℕ)
    (hu : n^49 ≤ U.card) (hi : U ⊆ Ico a (a + n^50))
    (hv : n^49 ≤ V.card) (hj : V ⊆ Ico b (b + n^50)) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ n^19 ∧
      9*p < 10*(good p U).card ∧ 9*p < 10*(good p V).card ∧
      ∃ t : ZMod p, (M : ZMod p) * t^2 = 1 := by
  obtain ⟨P, hP, hp⟩ := many_split n hn M hm hb
  let bad := fun W : Finset ℕ => P.filter fun p => 10*(good p W).card ≤ 9*p
  have hl (W : Finset ℕ) (p : ℕ) (h : p ∈ bad W) :
      p.Prime ∧ p ≤ n^19 ∧ 10*(good p W).card ≤ 9*p := by
    obtain ⟨h', h''⟩ := mem_filter.mp h
    exact ⟨(hp p h').1, (hp p h').2.2.1, h''⟩
  have hU := sparse_bad n hn U a hu hi (bad U) (hl U)
  have hV := sparse_bad n hn V b hv hj (bad V) (hl V)
  have hnot : ¬P ⊆ bad U ∪ bad V := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    omega
  obtain ⟨p, h, hn'⟩ := not_subset.mp hnot
  obtain ⟨hp', h2, hle, ht⟩ := hp p h
  refine ⟨p, hp', h2, hle, ?_, ?_, ht⟩
  · exact lt_of_not_ge fun hle => hn' (mem_union_left _ (mem_filter.mpr ⟨h, hle⟩))
  · exact lt_of_not_ge fun hle => hn' (mem_union_right _ (mem_filter.mpr ⟨h, hle⟩))

/-- The split conic meets the two sets even for a vanishing right hand side. -/
theorem hit {p : ℕ} [Fact p.Prime] (h2 : 2 < p) (U V : Finset ℕ)
    (hu : 9*p < 10*(good p U).card) (hv : 9*p < 10*(good p V).card)
    (a b c t : ZMod p) (ht : -(a*b) * t^2 = 1) :
    a ≠ 0 ∧ b ≠ 0 ∧ ∃ r ∈ good p U, ∃ s ∈ good p V, b*r^2 + a*s^2 = c := by
  have hn : -(a*b) * t^2 ≠ 0 := by rw [ht]; exact one_ne_zero
  obtain ⟨hnab, ht'⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp (neg_ne_zero.mp hnab)
  have hut : a*t ≠ 0 := mul_ne_zero ha (fun h => ht' (by rw [h]; norm_num))
  obtain ⟨r, hr, s, hs, e⟩ := meet h2 (good p U) (good p V) (by omega) (by omega)
    (by omega) (a*t) (c/b) hut
  refine ⟨ha, hb, r, hr, s, hs, ?_⟩
  have e' := (eq_div_iff hb).mp e
  linear_combination e' - (a * s^2) * ht

private theorem unique_left {p x y z : ℕ} {A B : Set ℕ}
    (h : (A+B).Pairwise Nat.Coprime) (hp : p.Prime) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B)
    (he : (x : ZMod p) + z = 0) (he' : (y : ZMod p) + z = 0) : x = y := by
  have hd := Nat.dvd_gcd
    ((ZMod.natCast_zmod_eq_zero_iff_dvd (x+z) p).mp (by simpa only [Nat.cast_add] using he))
    ((ZMod.natCast_zmod_eq_zero_iff_dvd (y+z) p).mp (by simpa only [Nat.cast_add] using he'))
  by_contra hne
  have hn : x+z ≠ y+z := fun e => hne (Nat.add_right_cancel e)
  rw [(h (Set.add_mem_add hx hz) (Set.add_mem_add hy hz) hn).gcd_eq_one] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

private theorem reduce_eq {p x z r s : ℕ} [Fact p.Prime] {m l d e J K : ℤ}
    (hm : (m : ZMod p) * e ≠ 0) (hl : (l : ZMod p) * d ≠ 0)
    (hx : m * x + J = d * (r : ℤ)^2) (hz : l * z + K = e * (s : ℤ)^2)
    (he : (l : ZMod p)*d*r^2 + (m : ZMod p)*e*s^2 = (l : ZMod p)*J + (m : ZMod p)*K) :
    (x : ZMod p) + z = 0 := by
  have hx' := congrArg (fun t : ℤ => (t : ZMod p)) hx
  have hz' := congrArg (fun t : ℤ => (t : ZMod p)) hz
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hx' hz'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero_iff.mp hm).1 (mul_ne_zero_iff.mp hl).1)
  linear_combination (l : ZMod p) * hx' + (m : ZMod p) * hz' + he

theorem obstruction (n : ℕ) (hn : 1000000 ≤ n)
    (A B : Set ℕ) (hc : (A+B).Pairwise Nat.Coprime)
    (m l d e J K : ℤ)
    (hcoeff : (m*e)*(l*d) ≠ 0) (hb : ((m*e)*(l*d)).natAbs ≤ n)
    (U V : Finset ℕ) (a b : ℕ)
    (hu : n^49 ≤ U.card) (hi : U ⊆ Ico a (a + n^50))
    (hv : n^49 ≤ V.card) (hj : V ⊆ Ico b (b + n^50))
    (ha : ∀ r ∈ U, ∃ x ∈ A, m * (x : ℤ) + J = d * (r : ℤ)^2)
    (hc' : ∀ s ∈ V, ∃ z ∈ B, l * (z : ℤ) + K = e * (s : ℤ)^2) : False := by
  obtain ⟨p, hp, h2, _, hU, hV, t, ht⟩ := find_prime n hn (-((m*e)*(l*d)))
    (neg_ne_zero.mpr hcoeff) (by simpa only [Int.natAbs_neg] using hb) U V a b hu hi hv hj
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [Int.cast_neg, Int.cast_mul] at ht
  obtain ⟨hm, hl, r, hr, s, hs, he⟩ := hit h2 U V hU hV ((m : ZMod p)*e) ((l : ZMod p)*d)
    ((l : ZMod p)*J + (m : ZMod p)*K) t ht
  obtain ⟨r₁, h₁, r₂, h₂, hne, er₁, er₂⟩ := (mem_filter.mp hr).2
  obtain ⟨s₁, hs₁, es⟩ := mem_image.mp (mem_filter.mp hs).1
  obtain ⟨x, hx, ex⟩ := ha r₁ h₁
  obtain ⟨y, hy, ey⟩ := ha r₂ h₂
  obtain ⟨z, hz, ez⟩ := hc' s₁ hs₁
  have hxy := unique_left hc hp hx hy hz
    (reduce_eq hm hl ex ez (by rw [er₁, es]; exact he))
    (reduce_eq hm hl ey ez (by rw [er₂, es]; exact he))
  subst y
  have hd := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hcoeff).2).2
  have heq := mul_left_cancel₀ hd (ex.symm.trans ey)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h <;> omega

end Erdos432.Split

end

/-! ## Main -/

section

namespace Erdos432.Split

open Finset
open scoped Pointwise

/-- All the hits of a general integer quadratic relation in one summand. -/
noncomputable def hits (n : ℕ) (A : Set ℕ) (m J d : ℤ) : Finset ℕ := by
  classical
  exact (range (n^99)).filter fun x : ℕ => x ∈ A ∧ ∃ r : ℤ, m * (x : ℤ) + J = d * r^2

private theorem get_roots {n : ℕ} (hn : 1000000 ≤ n) (A : Set ℕ) (m J d : ℤ)
    (hm : m ≠ 0) (hd : d ≠ 0) (hb : m.natAbs ≤ n)
    (hf : n^49 ≤ (hits n A m J d).card) :
    ∃ (U : Finset ℕ) (a : ℕ), n^49 ≤ U.card ∧ U ⊆ Finset.Ico a (a+n^50) ∧
      (∀ r ∈ U, ∃ x ∈ A, m * (x : ℤ) + J = d * (r : ℤ)^2) := by
  classical
  apply roots n hn A m J d hm hd hb _ hf
  intro x hx
  obtain ⟨hx', h, he⟩ := mem_filter.mp hx
  exact ⟨h, mem_range.mp hx', he⟩

/-- Arbitrary centres and signed coefficients. This holds for every pair
of sets, including finite ones, whose distinct sums are pairwise coprime. -/
theorem quadratic_bound (n : ℕ) (hn : 1000000 ≤ n) (A B : Set ℕ)
    (hc : (A+B).Pairwise Nat.Coprime) (m J d l K e : ℤ)
    (hm : m ≠ 0) (hd : d ≠ 0) (hl : l ≠ 0) (he : e ≠ 0)
    (hb : m.natAbs * d.natAbs * (l.natAbs * e.natAbs) ≤ n) :
    min (hits n A m J d).card (hits n B l K e).card < n^49 := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp h
  have hm' := Int.natAbs_pos.mpr hm
  have hd' := Int.natAbs_pos.mpr hd
  have hl' := Int.natAbs_pos.mpr hl
  have he' := Int.natAbs_pos.mpr he
  have hm'' : m.natAbs ≤ n :=
    (Nat.le_mul_of_pos_right _ hd').trans ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hl' he')).trans hb)
  have hl'' : l.natAbs ≤ n :=
    (Nat.le_mul_of_pos_right _ he').trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hm' hd')).trans hb)
  obtain ⟨U, a, hu, hi, ha⟩ := get_roots hn A m J d hm hd hm'' h₁
  obtain ⟨V, b, hv, hj, hz⟩ := get_roots hn B l K e hl he hl'' h₂
  refine obstruction n hn A B hc m l d e J K
    (mul_ne_zero (mul_ne_zero hm he) (mul_ne_zero hl hd)) ?_ U V a b hu hi hv hj ha hz
  simp only [Int.natAbs_mul]
  exact le_trans (le_of_eq (by ring)) hb

end Erdos432.Split

end

/-! ## Side -/

section

/-!
# A uniform one-side bound for unions of quadratic relations

At a given scale, the choice of a summand is made before choosing any of the
relations or the number of relations. Centres are completely unrestricted.
-/

namespace Erdos432.Split

open Finset
open scoped Pointwise

/-- No permitted quadratic relation captures as many as n^49 points below n^99. -/
def SparseQuadratics (n k : ℕ) (S : Set ℕ) : Prop :=
  ∀ m J d : ℤ, m ≠ 0 → d ≠ 0 → m.natAbs ≤ k → d.natAbs ≤ k →
    (hits n S m J d).card < n^49

/-- A single summand works simultaneously for every choice of coefficients. -/
theorem sparse_quadratics_side (n k : ℕ) (hn : 1000000 ≤ n) (hk : k^4 ≤ n)
    (A B : Set ℕ) (hc : (A+B).Pairwise Nat.Coprime) :
    SparseQuadratics n k A ∨ SparseQuadratics n k B := by
  classical
  by_cases hA : SparseQuadratics n k A
  · exact Or.inl hA
  right
  unfold SparseQuadratics at hA
  push_neg at hA
  obtain ⟨m,J,d,hm,hd,hmk,hdk,hlarge⟩ := hA
  intro l K e hl he hlk hek
  have hb : m.natAbs * d.natAbs * (l.natAbs * e.natAbs) ≤ n := by
    calc
      _ ≤ k*k*(k*k) := Nat.mul_le_mul (Nat.mul_le_mul hmk hdk) (Nat.mul_le_mul hlk hek)
      _ = k^4 := by ring
      _ ≤ _ := hk
  have h := quadratic_bound n hn A B hc m J d l K e hm hd hl he hb
  exact lt_of_not_ge (fun hge => (not_lt_of_ge (le_min hlarge hge)) h)

/-- The union counts an integer only once, even for overlapping relations. -/
noncomputable def unionHits (n : ℕ) (S : Set ℕ) {l : ℕ} (m J d : Fin l → ℤ) : Finset ℕ :=
  univ.biUnion fun i => hits n S (m i) (J i) (d i)

theorem mem_unionHits {x n l : ℕ} {S : Set ℕ} {m J d : Fin l → ℤ} :
    x ∈ unionHits n S m J d ↔
      x < n^99 ∧ x ∈ S ∧ ∃ i : Fin l, ∃ r : ℤ, m i * (x : ℤ) + J i = d i * r^2 := by
  classical
  simp only [unionHits, mem_biUnion, mem_univ, true_and, hits, mem_filter, mem_range]
  constructor
  · rintro ⟨i,hx,hS,h⟩
    exact ⟨hx,hS,i,h⟩
  · rintro ⟨hx,hS,i,h⟩
    exact ⟨i,hx,hS,h⟩

/-- The linear union bound includes the empty family. -/
theorem SparseQuadratics.union_bound {n k : ℕ} {S : Set ℕ} (hs : SparseQuadratics n k S)
    (l : ℕ) (m J d : Fin l → ℤ)
    (hb : ∀ i, m i ≠ 0 ∧ d i ≠ 0 ∧ (m i).natAbs ≤ k ∧ (d i).natAbs ≤ k) :
    (unionHits n S m J d).card ≤ l * (n^49 - 1) := by
  unfold unionHits
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Fin l, (n^49 - 1) := by
      apply sum_le_sum
      intro i _
      obtain ⟨hm,hd,hmk,hdk⟩ := hb i
      exact Nat.le_sub_one_of_lt (hs (m i) (J i) (d i) hm hd hmk hdk)
    _ = _ := by simp

/-- For each k one side is sparse for every individual relation and for
every finite union. The side may depend on k, A, B, but is fixed throughout
both universal bounds. Neither set is required to be infinite. -/
theorem quadratic_side_union_bound (k : ℕ) (hk : 1000000 ≤ k)
    (A B : Set ℕ) (hc : (A+B).Pairwise Nat.Coprime) :
    ∃ S : Set ℕ, (S = A ∨ S = B) ∧
      (∀ m J d : ℤ, m ≠ 0 → d ≠ 0 → m.natAbs ≤ k → d.natAbs ≤ k →
        (hits (k^4) S m J d).card < (k^4)^49) ∧
      (∀ (l : ℕ) (m J d : Fin l → ℤ),
        (∀ i, m i ≠ 0 ∧ d i ≠ 0 ∧ (m i).natAbs ≤ k ∧ (d i).natAbs ≤ k) →
        (unionHits (k^4) S m J d).card ≤ l * ((k^4)^49 - 1)) := by
  have hk4 : 1000000 ≤ k^4 :=
    hk.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < k) (show 1 ≤ 4 by decide))
  rcases sparse_quadratics_side (k^4) k hk4 le_rfl A B hc with hA | hB
  · exact ⟨A,Or.inl rfl,hA,hA.union_bound⟩
  · exact ⟨B,Or.inr rfl,hB,hB.union_bound⟩

end Erdos432.Split

end

/-! ## Extend -/

section

/-!
# Extension of two finite sets with pairwise coprime sum values

At each prime, reserve one residue for future elements on each side. The two
reserved residues must differ after reflecting the second side. Old sums may
have several representations. We only require coprimality for distinct values.
-/

namespace Erdos432.Extend

open Finset
open scoped Pointwise

/-- A choice of distinct unused residues after reflecting the right-hand set. -/
def Free (A B : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r s : ZMod p, r ≠ s ∧
    (∀ b ∈ B, r ≠ -(b : ZMod p)) ∧ (∀ a ∈ A, (a : ZMod p) ≠ s)

variable {A B : Finset ℕ}

theorem Free.swap (hf : Free A B) : Free B A := by
  intro p hp
  obtain ⟨r,s,hne,hr,hs⟩ := hf p hp
  refine ⟨-s,-r, neg_injective.ne hne.symm, ?_, ?_⟩
  · exact fun a ha => neg_injective.ne (hs a ha).symm
  · intro b hb heq
    apply hr b hb
    rw [heq, neg_neg]

/-- In particular a zero sum is impossible, by the condition at two. -/
theorem Free.pos (hf : Free A B) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) :
    0 < a + b := by
  obtain ⟨r,s,hne,hr,hs⟩ := hf 2 Nat.prime_two
  apply Nat.pos_of_ne_zero
  intro hz
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
  have two : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u = v := by decide
  exact hne (two r s (by simpa using hr 0 hb) (by simpa using (hs 0 ha).symm))

private theorem crt_above (N L : ℕ) (r : ∀ p : ℕ, ZMod p) :
    ∃ x : ℕ, L < x ∧ ∀ p : ℕ, p.Prime → p ≤ N → (x : ZMod p) = r p := by
  let P := (range (N+1)).filter Nat.Prime
  have hpr (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have hn (p : ℕ) (hp : p ∈ P) : id p ≠ 0 := (hpr p hp).ne_zero
  have hc : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p hp q hq hne => (Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hne
  let z := Nat.chineseRemainderOfFinset (fun p => (r p).val) id P hn hc
  let M := ∏ p ∈ P, p
  have hz : z.val < M := Nat.chineseRemainderOfFinset_lt_prod (fun p => (r p).val) id hn hc
  have hM : 1 ≤ M := Nat.zero_lt_of_lt hz
  refine ⟨z.val + (L + 1) * M, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (L+1) hM
    omega
  · intro p hp hle
    have hpm : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    have hd : p ∣ M := dvd_prod_of_mem id hpm
    have he := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (L+1))).add_left z.val
    rw [add_zero] at he
    haveI : NeZero p := ⟨hp.ne_zero⟩
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr (he.trans (z.property p hpm))).trans
      (ZMod.natCast_zmod_val (r p))

private theorem another_residue (p : ℕ) (hp : p.Prime) (r : ZMod p)
    (U : Finset ℕ) (hu : U.card + 1 < p) :
    ∃ s : ZMod p, r ≠ s ∧ ∀ u ∈ U, (u : ZMod p) ≠ s := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let T := U.image (fun u : ℕ => (u : ZMod p))
  have ht : T.card ≤ U.card := card_image_le
  have hnot : ¬ (univ : Finset (ZMod p)) ⊆ insert r T := by
    intro hsub
    have := (card_le_card hsub).trans (card_insert_le r T)
    rw [card_univ, ZMod.card] at this
    omega
  obtain ⟨s,_,hs⟩ := not_subset.mp hnot
  refine ⟨s, fun he => hs (mem_insert.mpr (.inl he.symm)), ?_⟩
  intro u hu he
  exact hs (mem_insert.mpr (.inr (mem_image.mpr ⟨u,hu,he⟩)))

/-- Testing freedom is finite. Larger primes automatically have enough residues. -/
theorem free_of_small (A B : Finset ℕ) (N : ℕ)
    (ha : A.card + 1 ≤ N) (hb : B.card + 1 ≤ N)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ N → ∃ r s : ZMod p, r ≠ s ∧
      (∀ b ∈ B, r ≠ -(b : ZMod p)) ∧ (∀ a ∈ A, (a : ZMod p) ≠ s)) : Free A B := by
  intro p hp
  by_cases h : p ≤ N
  · exact hsmall p hp h
  obtain ⟨u,_,hu⟩ := another_residue p hp 0 B (by omega)
  obtain ⟨v,hv,hv'⟩ := another_residue p hp (-u) A (by omega)
  exact ⟨-u,v,hv,fun b hb' => neg_injective.ne (hu b hb').symm,hv'⟩

private theorem insert_pairwise
    (h : ((↑A : Set ℕ) + (↑B : Set ℕ)).Pairwise Nat.Coprime) (x : ℕ)
    (h1 : ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, Nat.Coprime (x+b) (c+d))
    (h2 : ∀ b ∈ B, ∀ d ∈ B, b ≠ d → Nat.Coprime (x+b) (x+d)) :
    ((↑(insert x A) : Set ℕ) + (↑B : Set ℕ)).Pairwise Nat.Coprime := by
  intro m hm n hn hne
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hm
  obtain ⟨c,hc,d,hd,rfl⟩ := Set.mem_add.mp hn
  rcases mem_insert.mp ha with hax | ha' <;> rcases mem_insert.mp hc with hcx | hc'
  · subst a c
    exact h2 b hb d hd (fun e => hne (congrArg (x + ·) e))
  · subst a
    exact h1 b hb c hc' d hd
  · subst c
    exact (h1 d hd a ha' b hb).symm
  · exact h (Set.add_mem_add ha' hb) (Set.add_mem_add hc' hd) hne

/-- Insert one new left element above an arbitrary threshold. -/
theorem insert_left
    (h : ((↑A : Set ℕ) + (↑B : Set ℕ)).Pairwise Nat.Coprime) (hf : Free A B)
    (L : ℕ) :
    ∃ x : ℕ, L < x ∧ x ∉ A ∧
      ((↑(insert x A) : Set ℕ) + (↑B : Set ℕ)).Pairwise Nat.Coprime ∧
      Free (insert x A) B := by
  have choose_res (p : ℕ) : ∃ r s : ZMod p, p.Prime →
      r ≠ s ∧ (∀ b ∈ B, r ≠ -(b : ZMod p)) ∧ (∀ a ∈ A, (a : ZMod p) ≠ s) := by
    by_cases hp : p.Prime
    · obtain ⟨r,s,hrs⟩ := hf p hp
      exact ⟨r,s,fun _ => hrs⟩
    · exact ⟨0,0,fun h' => (hp h').elim⟩
  choose r s hrs using choose_res
  let N := A.sup id + B.sup id + A.card + 2
  obtain ⟨x,hx,hcong⟩ := crt_above N (L + N) r
  have avoid (p : ℕ) (hp : p.Prime) (b : ℕ) (hb : b ∈ B) (hd : p ∣ x+b) : N < p := by
    apply lt_of_not_ge
    intro hle
    have he := (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    rw [Nat.cast_add, hcong p hp hle] at he
    exact (hrs p hp).2.1 b hb (eq_neg_of_add_eq_zero_left he)
  have ha (a : ℕ) (ha : a ∈ A) : a ≤ A.sup id := le_sup (f := id) ha
  have hb (b : ℕ) (hb : b ∈ B) : b ≤ B.sup id := le_sup (f := id) hb
  refine ⟨x, by omega, ?_, insert_pairwise h x ?_ ?_, ?_⟩
  · intro hxa
    have := ha x hxa
    unfold N at hx
    omega
  · intro b hb' c hc d hd
    apply Nat.coprime_of_dvd'
    intro p hp hp1 hp2
    have hh := avoid p hp b hb' hp1
    have hl := Nat.le_of_dvd (hf.pos hc hd) hp2
    have hca := ha c hc
    have hdb := hb d hd
    unfold N at hh
    omega
  · intro b hb' d hd hne
    apply Nat.coprime_of_dvd'
    intro p hp hp1 hp2
    have hh := avoid p hp b hb' hp1
    have hdb := hb d hd
    have hbb := hb b hb'
    unfold N at hh
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv : p ∣ d - b := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hp2 hp1
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
      omega
    · have hdiv : p ∣ b - d := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hp1 hp2
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdiv
      omega
  · intro p hp
    obtain ⟨hne,hr,hs⟩ := hrs p hp
    by_cases hle : p ≤ N
    · refine ⟨r p, s p, hne, hr, ?_⟩
      intro a ha'
      rcases mem_insert.mp ha' with hax | hA
      · rw [hax, hcong p hp hle]
        exact hne
      · exact hs a hA
    · have hcard := card_insert_le x A
      unfold N at hle
      obtain ⟨z,hz,hz'⟩ := another_residue p hp (r p) (insert x A) (by omega)
      exact ⟨r p,z,hz,hr,hz'⟩

private structure Board where
  left : Finset ℕ
  right : Finset ℕ
  cop : ((↑left : Set ℕ) + (↑right : Set ℕ)).Pairwise Nat.Coprime
  free : Free left right

private theorem advance (D : Board) (L : ℕ) :
    ∃ D' : Board, ∃ x y : ℕ, L < x ∧ L < y ∧
      D'.left = insert x D.left ∧ D'.right = insert y D.right := by
  obtain ⟨x,hx,_,hc,hf⟩ := insert_left D.cop D.free L
  rw [add_comm] at hc
  obtain ⟨y,hy,_,hc',hf'⟩ := insert_left hc hf.swap L
  rw [add_comm] at hc'
  exact ⟨⟨_,_,hc',hf'.swap⟩,x,y,hx,hy,rfl,rfl⟩

private theorem increasing_union (S : ℕ → Finset ℕ) (cut : ℕ)
    (hs : ∀ n, ∃ x : ℕ, cut + n < x ∧ S (n+1) = insert x (S n)) :
    Monotone S ∧ (⋃ i, (↑(S i) : Set ℕ)).Infinite ∧
    (↑(S 0) : Set ℕ) ⊆ (⋃ i, (↑(S i) : Set ℕ)) ∧
    ∀ a ∈ ⋃ i, (↑(S i) : Set ℕ), a ∉ S 0 → cut < a := by
  refine ⟨monotone_nat_of_le_succ ?_, Set.infinite_of_forall_exists_gt ?_,
    Set.subset_iUnion (fun i => (↑(S i) : Set ℕ)) 0, ?_⟩
  · intro n
    obtain ⟨x,_,hx⟩ := hs n
    rw [hx]
    exact subset_insert x (S n)
  · intro n
    obtain ⟨x,hx,he⟩ := hs n
    refine ⟨x, Set.mem_iUnion.mpr ⟨n+1, ?_⟩, by omega⟩
    change x ∈ S (n+1)
    rw [he]
    exact mem_insert_self x _
  · intro a ha h0
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    change a ∈ S i at hi
    induction i with
    | zero => exact (h0 hi).elim
    | succ i ih =>
      obtain ⟨x,hx,he⟩ := hs i
      rw [he] at hi
      rcases mem_insert.mp hi with hax | ha'
      · omega
      · exact ih ha'

/-- A finite pair satisfying the two-residue condition extends to an infinite
pair without introducing any additional elements at or below the cutoff. -/
theorem extend (A B : Finset ℕ)
    (h : ((↑A : Set ℕ) + (↑B : Set ℕ)).Pairwise Nat.Coprime)
    (hf : Free A B) (cut : ℕ) :
    ∃ A' B' : Set ℕ, A'.Infinite ∧ B'.Infinite ∧ (A' + B').Pairwise Nat.Coprime ∧
      (↑A : Set ℕ) ⊆ A' ∧ (↑B : Set ℕ) ⊆ B' ∧
      (∀ a ∈ A', a ∉ A → cut < a) ∧ (∀ b ∈ B', b ∉ B → cut < b) := by
  choose next hnext using advance
  let D : ℕ → Board := Nat.rec ⟨A,B,h,hf⟩ (fun n d => next d (cut+n))
  let U := fun n => (D n).left
  let V := fun n => (D n).right
  have hu (n : ℕ) : ∃ x : ℕ, cut+n < x ∧ U (n+1) = insert x (U n) := by
    obtain ⟨x,_,hx,_,he,_⟩ := hnext (D n) (cut+n)
    exact ⟨x,hx,he⟩
  have hv (n : ℕ) : ∃ y : ℕ, cut+n < y ∧ V (n+1) = insert y (V n) := by
    obtain ⟨_,y,_,hy,_,he⟩ := hnext (D n) (cut+n)
    exact ⟨y,hy,he⟩
  obtain ⟨hmu,hiu,hsu,hcu⟩ := increasing_union U cut hu
  obtain ⟨hmv,hiv,hsv,hcv⟩ := increasing_union V cut hv
  refine ⟨_,_,hiu,hiv,?_,hsu,hsv,hcu,hcv⟩
  intro m hm n hn hne
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hm
  obtain ⟨c,hc,d,hd,rfl⟩ := Set.mem_add.mp hn
  obtain ⟨i,hai⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j,hbj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k,hck⟩ := Set.mem_iUnion.mp hc
  obtain ⟨l,hdl⟩ := Set.mem_iUnion.mp hd
  let t := i+j+k+l
  have hat : a ∈ U t := hmu (show i ≤ t by unfold t; omega) hai
  have hbt : b ∈ V t := hmv (show j ≤ t by unfold t; omega) hbj
  have hct : c ∈ U t := hmu (show k ≤ t by unfold t; omega) hck
  have hdt : d ∈ V t := hmv (show l ≤ t by unfold t; omega) hdl
  exact (D t).cop (Set.add_mem_add hat hbt) (Set.add_mem_add hct hdt) hne

end Erdos432.Extend

end

/-! ## Necessary -/

section

namespace Erdos432.Extend

open Finset
open scoped Pointwise

private theorem repeated {A B : Set ℕ} (hi : A.Infinite) (h : (A+B).Pairwise Nat.Coprime)
    (p : ℕ) (hp : p.Prime) :
    ∃ r : ZMod p, (∃ a ∈ A, (a : ZMod p) = r) ∧ ∀ b ∈ B, r ≠ -(b : ZMod p) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, hx, y, hy, hne, he⟩ := hi.exists_ne_map_eq_of_mapsTo
    (f := fun x : ℕ => (x : ZMod p)) (fun _ _ => Set.mem_univ _) Set.finite_univ
  refine ⟨x, ⟨x, hx, rfl⟩, ?_⟩
  intro b hb hxb
  have h₁ : p ∣ x + b := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hxb])
  have h₂ : p ∣ y + b := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [← he, hxb])
  have hd := Nat.dvd_gcd h₁ h₂
  have hn : x+b ≠ y+b := fun h => hne (Nat.add_right_cancel h)
  rw [(h (Set.add_mem_add hx hb) (Set.add_mem_add hy hb) hn).gcd_eq_one] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

theorem necessary {A B : Finset ℕ} {X Y : Set ℕ}
    (hx : X.Infinite) (hy : Y.Infinite) (h : (X+Y).Pairwise Nat.Coprime)
    (ha : (↑A : Set ℕ) ⊆ X) (hb : (↑B : Set ℕ) ⊆ Y) :
    ((↑A : Set ℕ) + (↑B : Set ℕ)).Pairwise Nat.Coprime ∧ Free A B := by
  constructor
  · exact h.mono (Set.add_subset_add ha hb)
  intro p hp
  obtain ⟨r, _, hr⟩ := repeated hx h p hp
  obtain ⟨s, ⟨b, hby, e⟩, hs⟩ := repeated hy (by rw [add_comm]; exact h) p hp
  refine ⟨r, -s, by rw [← e]; exact hr b hby, fun b h => hr b (hb h), ?_⟩
  intro a h₁ h₂
  apply hs a (ha h₁)
  rw [h₂, neg_neg]

theorem free_of_prime (A B : Finset ℕ) (N H : ℕ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hh : N < H+H)
    (hg : ∀ a ∈ A, ∀ b ∈ B, Nat.Prime (a+b) ∧ H < a+b ∧ a+b ≤ N) :
    ((↑A : Set ℕ) + (↑B : Set ℕ)).Pairwise Nat.Coprime ∧ Free A B := by
  constructor
  · intro x hx y hy hne
    obtain ⟨a,ha',b,hb',rfl⟩ := Set.mem_add.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Set.mem_add.mp hy
    exact (Nat.coprime_primes (hg a ha' b hb').1 (hg c hc d hd).1).mpr hne
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hA : A.card ≤ (Ioc H N).card :=
    card_le_card_of_injOn (fun x => x + b) (fun x hx => mem_Ioc.mpr (hg x hx b hb).2)
      (fun _ _ _ _ e => Nat.add_right_cancel e)
  have hB : B.card ≤ (Ioc H N).card :=
    card_le_card_of_injOn (fun y => a + y) (fun y hy => mem_Ioc.mpr (hg a ha y hy).2)
      (fun _ _ _ _ e => Nat.add_left_cancel e)
  rw [Nat.card_Ioc] at hA hB
  apply free_of_small A B H (by omega) (by omega)
  intro p hp h
  have hn (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ B) : (x : ZMod p) ≠ -(y : ZMod p) := by
    intro he
    have hd : p ∣ x + y := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [he])
    exact (ne_of_lt (h.trans_lt (hg x hx y hy).2.1))
      ((Nat.prime_dvd_prime_iff_eq hp (hg x hx y hy).1).mp hd)
  exact ⟨a, -(b : ZMod p), hn a ha b hb, hn a ha, fun x hx => hn x hx b hb⟩

/-- Exact finite criterion for extending both summands, without adding
any new point below a prescribed cutoff. Only primes up to max(card)+1 occur. -/
theorem extension_iff (A B : Finset ℕ) (cut : ℕ) :
    (∃ X Y : Set ℕ, X.Infinite ∧ Y.Infinite ∧ (X+Y).Pairwise Nat.Coprime ∧
      (↑A : Set ℕ) ⊆ X ∧ (↑B : Set ℕ) ⊆ Y ∧
      (∀ x ∈ X, x ∉ A → cut < x) ∧ (∀ y ∈ Y, y ∉ B → cut < y)) ↔
    ((↑A : Set ℕ) + (↑B : Set ℕ)).Pairwise Nat.Coprime ∧
    ∀ p : ℕ, p.Prime → p ≤ max A.card B.card + 1 → ∃ r s : ZMod p, r ≠ s ∧
      (∀ b ∈ B, r ≠ -(b : ZMod p)) ∧ (∀ a ∈ A, (a : ZMod p) ≠ s) := by
  constructor
  · rintro ⟨X,Y,hx,hy,h,ha,hb,_⟩
    obtain ⟨h₁,h₂⟩ := necessary hx hy h ha hb
    exact ⟨h₁, fun p hp _ => h₂ p hp⟩
  · rintro ⟨h, hfree⟩
    exact extend A B h (free_of_small A B (max A.card B.card + 1)
      (by omega) (by omega) hfree) cut

end Erdos432.Extend

end

/-! ## Example -/

section

/-!
# The prime-by-prime half-residue hypothesis can fail on both sides
This is an obstruction to applying the inverse sieve theorem directly.
-/

namespace Erdos432.Extend
open Finset
open scoped Pointwise

def rows : Finset ℕ := {42, 84, 126, 168}

def cols : Finset ℕ := {575, 65, 185, 515, 5, 1805}

private theorem small_prime (n : ℕ) (h : 7 < n ∧ n < 45*45 ∧
    ∀ i : Fin 43, ¬ (i.val+2) ∣ n) : n.Prime ∧ 7 < n := by
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, h.1⟩
  intro m hm he
  have hh := he.trans_lt (Nat.sqrt_lt.mpr h.2.1)
  simpa only [Nat.sub_add_cancel hm] using h.2.2 ⟨m-2, by omega⟩

set_option maxHeartbeats 1000000 in
theorem grid_primes : ∀ a ∈ rows, ∀ b ∈ cols, (a+b).Prime ∧ 7 < a+b := by
  simp only [rows,cols,forall_mem_insert,mem_singleton,forall_eq]
  repeat' first | (apply small_prime; decide) | apply And.intro

theorem grid_extendible :
    ((↑rows : Set ℕ) + (↑cols : Set ℕ)).Pairwise Nat.Coprime ∧ Free rows cols := by
  constructor
  · intro x hx y hy hne
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Set.mem_add.mp hy
    exact (Nat.coprime_primes (grid_primes a ha b hb).1 (grid_primes c hc d hd).1).mpr hne
  apply free_of_small rows cols 7 (by decide) (by decide)
  intro p hp h
  have hn (x : ℕ) (hx : x ∈ rows) (y : ℕ) (hy : y ∈ cols) :
      (x : ZMod p) ≠ -(y : ZMod p) := by
    intro he
    have hd : p ∣ x + y := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [he])
    exact (ne_of_lt (h.trans_lt (grid_primes x hx y hy).2))
      ((Nat.prime_dvd_prime_iff_eq hp (grid_primes x hx y hy).1).mp hd)
  have ha : 42 ∈ rows := by decide
  have hb : 5 ∈ cols := by decide
  exact ⟨42, -(5 : ZMod p), hn 42 ha 5 hb, hn 42 ha, fun x hx => hn x hx 5 hb⟩

open scoped Classical
/-- Neither summand of this infinite pair satisfies the pointwise half-size
support hypothesis, even in every sufficiently long initial segment. -/
theorem half_fails_both :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (A+B).Pairwise Nat.Coprime ∧
      ∀ N : ℕ, 1805 ≤ N →
        4 ≤ (((Icc 1 N).filter fun x => x ∈ A).image fun a => a % 5).card ∧
        6 ≤ (((Icc 1 N).filter fun x => x ∈ B).image fun b => b % 7).card := by
  classical
  obtain ⟨hc,hf⟩ := grid_extendible
  obtain ⟨A,B,ha,hb,h,hu,hv,hx,hy⟩ := extend rows cols hc hf 1805
  refine ⟨A,B,ha,hb,fun z => (by have := hx 0 z (by decide); omega),
    fun z => (by have := hy 0 z (by decide); omega),h,?_⟩
  intro N hn
  have su : rows ⊆ (Icc 1 N).filter fun x => x ∈ A := by
    intro x h
    have h' : rows ⊆ Icc 1 1805 := by simp [rows, insert_subset_iff]
    have hh := mem_Icc.mp (h' h)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.1,hh.2.trans hn⟩,hu h⟩
  have sv : cols ⊆ (Icc 1 N).filter fun x => x ∈ B := by
    intro x h
    have h' : cols ⊆ Icc 1 1805 := by simp [cols, insert_subset_iff]
    have hh := mem_Icc.mp (h' h)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.1,hh.2.trans hn⟩,hv h⟩
  constructor
  · exact le_trans (show 4 ≤ (rows.image fun x => x % 5).card by decide)
      (card_le_card (image_subset_image su))
  · exact le_trans (show 6 ≤ (cols.image fun x => x % 7).card by decide)
      (card_le_card (image_subset_image sv))

end Erdos432.Extend

end

/-! ## Popular -/

section

/-!
A finite dense bipartite graph contains a complete rectangle with a prescribed
number of columns. All bounds are integral. No uniformity of the row degrees
is assumed.
-/

namespace Erdos432.Popular
open Finset

private theorem edges (A Y : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E] :
    (∑ x ∈ A, (Y.filter fun y => E x y).card) =
      ∑ y ∈ Y, (A.filter fun x => E x y).card := by
  simp only [card_filter]
  rw [sum_comm]

private theorem pick (A Y : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E]
    (L D : ℕ) (hY : Y.Nonempty)
    (h : Y.card * L ≤ (∑ x ∈ A, (Y.filter fun y => E x y).card) * D) :
    ∃ y ∈ Y, L ≤ (A.filter fun x => E x y).card * D := by
  rw [edges, sum_mul] at h
  by_contra hnone
  have hs : (∑ y ∈ Y, (A.filter fun x => E x y).card * D) < ∑ _y ∈ Y, L := by
    exact sum_lt_sum_of_nonempty hY fun y hy =>
      lt_of_not_ge fun hle => hnone ⟨y, hy, hle⟩
  rw [sum_const, nsmul_eq_mul] at hs
  exact (not_lt_of_ge h) hs

/-- Choose distinct columns with many common neighbours. -/
theorem popular (X Y : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E]
    (C j : ℕ) (hX : X.Nonempty) (hY : Y.Nonempty) (hC : 0 < C) (hj : 0 < j)
    (hdeg : ∀ y ∈ Y, C ≤ (X.filter (fun x => E x y)).card)
    (hlarge : 4*j*X.card ≤ Y.card*C) :
    ∃ (B A : Finset ℕ), B ⊆ Y ∧ B.card = j ∧ A ⊆ X ∧
      C^j ≤ A.card * 2 * (4*X.card)^(j-1) ∧ ∀ a ∈ A, ∀ b ∈ B, E a b := by
  let d := fun x => (Y.filter fun y => E x y).card
  let H := X.filter fun x => Y.card*C ≤ 2*X.card*d x
  have hHX : H ⊆ X := filter_subset _ _
  have hsum : Y.card*C ≤ ∑ x ∈ X, d x := by
    unfold d
    rw [edges]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hdeg
  -- The low-degree rows contain at most half of the guaranteed edge count.
  have hlow : 2 * (∑ x ∈ X \ H, d x) ≤ Y.card*C := by
    refine Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr hX)
    calc
      _ = ∑ x ∈ X \ H, 2 * X.card * d x := by rw [← mul_sum]; ring
      _ ≤ ∑ _x ∈ X \ H, Y.card*C := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hxX, hxH⟩ := mem_sdiff.mp hx
        exact (lt_of_not_ge fun h => hxH (mem_filter.mpr ⟨hxX, h⟩)).le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  have hhigh : Y.card*C ≤ (∑ x ∈ H, d x) * 2 := by
    have hsplit := sum_sdiff (f := d) hHX
    omega
  -- Keep every intermediate row inside H, so fresh columns remain available.
  have build : ∀ m : ℕ, 0 < m → m ≤ j →
      ∃ (B A : Finset ℕ), B ⊆ Y ∧ B.card = m ∧ A ⊆ H ∧
        C^m ≤ A.card * 2 * (4*X.card)^(m-1) ∧ ∀ a ∈ A, ∀ b ∈ B, E a b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro _ hmj
      by_cases hm0 : m = 0
      · subst m
        obtain ⟨y, hy, hycard⟩ := pick H Y E C 2 hY hhigh
        refine ⟨{y}, H.filter (fun x => E x y), singleton_subset_iff.mpr hy,
          card_singleton _, filter_subset _ _, by simpa using hycard, ?_⟩
        intro a ha b hb
        rw [mem_singleton.mp hb]
        exact (mem_filter.mp ha).2
      obtain ⟨B, A, hBY, hB, hAH, hA, hAB⟩ := ih (by omega) (by omega)
      let R := fun x y => y ∉ B ∧ E x y
      have hnew : ∀ x ∈ A, Y.card*C ≤ (Y.filter fun y => R x y).card * (4*X.card) := by
        intro x hx
        have hd : Y.card*C ≤ 2 * X.card * d x := (mem_filter.mp (hAH hx)).2
        have hcov : (Y.filter fun y => E x y) ⊆ (Y.filter fun y => R x y) ∪ B := by
          intro y hy
          by_cases hyB : y ∈ B
          · exact mem_union.mpr (.inr hyB)
          · obtain ⟨hyY, hxy⟩ := mem_filter.mp hy
            exact mem_union.mpr (.inl (mem_filter.mpr ⟨hyY, hyB, hxy⟩))
        have hsub := ((card_le_card hcov).trans (card_union_le _ _)).trans
          (Nat.add_le_add_left (hB.le.trans (show m ≤ j by omega)) _)
        have htwice : 2 * (Y.card*C) ≤
            (Y.filter fun y => R x y).card * (4*X.card) + 4*j*X.card := by
          calc
            _ ≤ 2 * (2 * X.card * d x) := Nat.mul_le_mul_left _ hd
            _ = (4*X.card) * d x := by ring
            _ ≤ (4*X.card) * ((Y.filter fun y => R x y).card + j) :=
              Nat.mul_le_mul_left _ hsub
            _ = _ := by ring
        omega
      have havg : Y.card * (A.card * C) ≤
          (∑ x ∈ A, (Y.filter fun y => R x y).card) * (4*X.card) := by
        have h := sum_le_sum hnew
        rw [sum_const, nsmul_eq_mul, ← sum_mul] at h
        exact (show Y.card * (A.card * C) = A.card * (Y.card * C) by ring).trans_le h
      obtain ⟨y, hy, hkeep⟩ := pick A Y R (A.card*C) (4*X.card) hY havg
      let V := A.filter fun x => R x y
      have hV : C^m.succ ≤ V.card * 2 * (4*X.card)^(m.succ-1) := by
        calc
          _ = C^m * C := pow_succ _ _
          _ ≤ A.card * 2 * (4*X.card)^(m-1) * C := Nat.mul_le_mul_right _ hA
          _ = A.card*C * (2 * (4*X.card)^(m-1)) := by ring
          _ ≤ V.card * (4*X.card) * (2 * (4*X.card)^(m-1)) := Nat.mul_le_mul_right _ hkeep
          _ = _ := by
            rw [show m.succ-1 = (m-1)+1 by omega, pow_succ]
            ring
      have hVy : y ∉ B := by
        have hpos : 0 < V.card := by
          by_contra hz
          rw [Nat.eq_zero_of_not_pos hz, zero_mul, zero_mul] at hV
          exact (not_lt_of_ge hV) (Nat.pow_pos hC)
        obtain ⟨x, hx⟩ := card_pos.mp hpos
        exact (mem_filter.mp hx).2.1
      refine ⟨insert y B, V, insert_subset hy hBY, by rw [card_insert_of_not_mem hVy, hB],
        (filter_subset _ _).trans hAH, hV, ?_⟩
      intro x hx b hb
      obtain ⟨hxA, _, hxy⟩ := mem_filter.mp hx
      rcases mem_insert.mp hb with rfl | hb
      · exact hxy
      · exact hAB x hxA b hb
  obtain ⟨B, A, hBY, hB, hAH, hA, hAB⟩ := build j hj le_rfl
  exact ⟨B, A, hBY, hB, hAH.trans hHX, hA, hAB⟩

end Erdos432.Popular

end

/-! ## PrimeGrid -/

section

open Finset

namespace Erdos432.Popular

/-- Number of primes in the half-open interval (H, N]. -/
def primeCount (N H : ℕ) := ((Ioc H N).filter Nat.Prime).card

/-- Number of positive integers up to N coprime to W. -/
def coprimeCount (N W : ℕ) := ((Icc 1 N).filter W.Coprime).card

private theorem coprime_blocks (k W : ℕ) :
    ((Ico 1 (1 + k * W)).filter W.Coprime).card = k * W.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Ico_union_Ico_eq_Ico
      (show 1 ≤ 1 + k * W from Nat.le_add_right _ _)
      (show 1 + k * W ≤ 1 + k * W + W from Nat.le_add_right _ _),
      filter_union,card_union_of_disjoint,ih,Nat.filter_coprime_Ico_eq_totient,Nat.succ_mul]
    exact (Ico_disjoint_Ico_consecutive _ _ _).mono (filter_subset _ _) (filter_subset _ _)

/-- Every full block has the same number of reduced residue classes. -/
theorem coprimeCount_of_dvd (N W : ℕ) (hdiv : W ∣ N) :
    coprimeCount N W = (N/W)*Nat.totient W := by
  have hI : Icc 1 N = Ico 1 (1 + N/W*W) := by
    rw [Nat.div_mul_cancel hdiv]
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [coprimeCount,hI,coprime_blocks]

private def shifts (H W : ℕ) := (Icc 1 (H/W)).image (fun i => W*i)

private theorem shifts_card (H W : ℕ) (hW : 1 ≤ W) :
    (shifts H W).card = H/W := by
  have hi : Function.Injective (fun i => W*i) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hW h
  rw [shifts, card_image_of_injective _ hi, Nat.card_Icc, Nat.add_sub_cancel]

private theorem shifts_mem {H W y : ℕ} (hW : 1 ≤ W) (hy : y ∈ shifts H W) :
    y ∈ Icc 1 H ∧ W ∣ y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hW hi1, ?_⟩,dvd_mul_right _ _⟩
  exact (Nat.mul_le_mul_left _ hi2).trans (Nat.mul_div_le _ _)

private theorem prime_column (N H W y : ℕ) (hW : 1 ≤ W) (hWH : W ≤ H)
    (hy : y ∈ shifts H W) :
    primeCount N H ≤ (((Icc 1 N).filter W.Coprime).filter
      (fun x => Nat.Prime (x+y) ∧ H < x+y ∧ x+y ≤ N)).card := by
  obtain ⟨hy1,hy2⟩ := shifts_mem hW hy
  have hyH := (mem_Icc.mp hy1).2
  apply card_le_card_of_injOn (fun p => p-y)
  · intro p hp
    obtain ⟨hp0,hp1⟩ := mem_filter.mp hp
    obtain ⟨hHp,hpN⟩ := mem_Ioc.mp hp0
    have hpy : p-y+y = p := Nat.sub_add_cancel (by omega)
    have hcop : W.Coprime p := Nat.coprime_comm.mpr
      (hp1.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hW hd; omega))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩, ?_⟩
    · exact (Nat.coprime_add_iff_left hy2).mp (by rw [hpy];exact hcop)
    · rw [hpy]
      exact ⟨hp1,hHp,hpN⟩
  · intro p hp q hq he
    have hp' := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).1
    dsimp only at he
    omega

/-- All cross sums are primes in (H, N]. The count works even for incomplete
blocks of residue classes modulo W. -/
theorem prime_grid_general (N H W j : ℕ) (hW : 1 ≤ W) (hWH : W ≤ H)
    (hHN : H < N) (hj : 1 ≤ j) (hc : 0 < primeCount N H)
    (hsize : 4*j*coprimeCount N W ≤ (H/W)*primeCount N H) :
    ∃ A B : Finset ℕ, A ⊆ Icc 1 N ∧ B ⊆ Icc 1 H ∧ B.card = j ∧
      primeCount N H ^ j ≤ A.card * 2 * (4*coprimeCount N W)^(j-1) ∧
      ∀ a ∈ A, ∀ b ∈ B, Nat.Prime (a+b) ∧ H < a+b ∧ a+b ≤ N := by
  let X := (Icc 1 N).filter W.Coprime
  let Y := shifts H W
  have hX : X.Nonempty :=
    ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,Nat.coprime_one_right W⟩⟩
  have hYc : Y.card = H/W := shifts_card H W hW
  have hY : Y.Nonempty := card_pos.mp (hYc.symm ▸ Nat.div_pos hWH hW)
  obtain ⟨B,A,hB,hjB,hA,hsizeA,hab⟩ :=
    popular X Y (fun x y => Nat.Prime (x+y) ∧ H < x+y ∧ x+y ≤ N)
      (primeCount N H) j hX hY hc hj (fun y hy => prime_column N H W y hW hWH hy)
      (by rw [hYc]; exact hsize)
  exact ⟨A,B,hA.trans (filter_subset _ _),
    fun _ hb => (shifts_mem hW (hB hb)).1,hjB,hsizeA,hab⟩

/-- A finite grid of primes from a density estimate, with the count
of admissible rows expressed using Euler's totient. -/
theorem prime_grid (N H W j : ℕ) (hW : 1 ≤ W) (hWH : W ≤ H)
    (hHN : H < N) (hdiv : W ∣ N) (hj : 1 ≤ j) (hc : 0 < primeCount N H)
    (hsize : 4*j*((N/W)*Nat.totient W) ≤ (H/W)*primeCount N H) :
    ∃ A B : Finset ℕ, A ⊆ Icc 1 N ∧ B ⊆ Icc 1 H ∧ B.card = j ∧
      primeCount N H ^ j ≤ A.card * 2 * (4*((N/W)*Nat.totient W))^(j-1) ∧
      ∀ a ∈ A, ∀ b ∈ B, Nat.Prime (a+b) ∧ H < a+b ∧ a+b ≤ N := by
  rw [← coprimeCount_of_dvd N W hdiv] at hsize ⊢
  exact prime_grid_general N H W j hW hWH hHN hj hc hsize

end Erdos432.Popular

end

/-! ## Lift -/

section

namespace Erdos432.Popular
open Finset
open scoped Pointwise

/-- Inserting elements above N leaves the finite truncation unchanged. -/
private theorem initial {A : Finset ℕ} {X : Set ℕ} {N : ℕ}
    (hA : A ⊆ Icc 1 N) (ha : (A : Set ℕ) ⊆ X)
    (hx : ∀ x ∈ X, x ∉ A → N < x) :
    0 ∉ X ∧ X ∩ Set.Icc 1 N = (A : Set ℕ) := by
  constructor
  · intro h
    by_cases h0 : 0 ∈ A
    · have := (mem_Icc.mp (hA h0)).1
      omega
    · exact Nat.not_lt_zero _ (hx _ h h0)
  · ext x
    constructor
    · intro h
      exact by_contra fun he => (not_lt_of_ge h.2.2) (hx x h.1 he)
    · intro h
      exact ⟨ha h,mem_Icc.mp (hA h)⟩

/-- No additional sums can enter the initial interval. -/
private theorem initial_sums {A B : Finset ℕ} {X Y : Set ℕ} {N H : ℕ}
    (ha : (A : Set ℕ) ⊆ X) (hb : (B : Set ℕ) ⊆ Y)
    (hx : ∀ x ∈ X, x ∉ A → N < x) (hy : ∀ y ∈ Y, y ∉ B → N < y)
    (hg : ∀ a ∈ A, ∀ b ∈ B, Nat.Prime (a+b) ∧ H < a+b ∧ a+b ≤ N) :
    (X+Y) ∩ Set.Icc 1 N = (↑(A+B) : Set ℕ) := by
  ext s
  constructor
  · rintro ⟨hs,h1,h2⟩
    obtain ⟨a,ha',b,hb',rfl⟩ := Set.mem_add.mp hs
    have h₁ : a ∈ A := by
      by_contra h
      have := hx a ha' h
      omega
    have h₂ : b ∈ B := by
      by_contra h
      have := hy b hb' h
      omega
    exact Finset.mem_add.mpr ⟨a,h₁,b,h₂,rfl⟩
  · intro h
    obtain ⟨a,ha',b,hb',rfl⟩ := Finset.mem_add.mp h
    obtain ⟨hp,_,hle⟩ := hg a ha' b hb'
    exact ⟨Set.add_mem_add (ha ha') (hb hb'),hp.pos,hle⟩

/-- A grid whose sums are primes in the upper part of the interval gives
infinite positive sets, preserving the grid and all its sums up to N. -/
theorem lift_prime_grid (A B : Finset ℕ) (N H : ℕ)
    (ha : A.Nonempty) (hb : B.Nonempty) (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (hh : N < H+H)
    (hg : ∀ a ∈ A, ∀ b ∈ B, Nat.Prime (a+b) ∧ H < a+b ∧ a+b ≤ N) :
    ∃ X Y : Set ℕ, X.Infinite ∧ Y.Infinite ∧ 0 ∉ X ∧ 0 ∉ Y ∧
      (X+Y).Pairwise Nat.Coprime ∧
      X ∩ Set.Icc 1 N = (A : Set ℕ) ∧ Y ∩ Set.Icc 1 N = (B : Set ℕ) ∧
      (X+Y) ∩ Set.Icc 1 N = (↑(A+B) : Set ℕ) := by
  obtain ⟨h,hf⟩ := Extend.free_of_prime A B N H ha hb hh hg
  obtain ⟨X,Y,hX,hY,hcop,hAX,hBY,hx,hy⟩ := Extend.extend A B h hf N
  obtain ⟨hx0,hxA⟩ := initial hA hAX hx
  obtain ⟨hy0,hyB⟩ := initial hB hBY hy
  exact ⟨X,Y,hX,hY,hx0,hy0,hcop,hxA,hyB,initial_sums hAX hBY hx hy hg⟩

/-- Quantitative one-cutoff construction. The two sets may depend on the cutoff.
The second set has exactly j points through N and all sums through N are primes.
The lower bound counts distinct sums, regardless of their multiplicities. -/
theorem infinite_prime_grid (N H W j : ℕ) (hW : 1 ≤ W) (hWH : W ≤ H)
    (hHN : H < N) (hh : N < H+H) (hdiv : W ∣ N) (hj : 1 ≤ j)
    (hc : 0 < primeCount N H)
    (hsize : 4*j*((N/W)*Nat.totient W) ≤ (H/W)*primeCount N H) :
    ∃ X Y : Set ℕ, X.Infinite ∧ Y.Infinite ∧ 0 ∉ X ∧ 0 ∉ Y ∧
      (X+Y).Pairwise Nat.Coprime ∧
      (Y ∩ Set.Icc 1 N).ncard = j ∧
      (∀ s ∈ (X+Y) ∩ Set.Icc 1 N, Nat.Prime s ∧ H < s) ∧
      primeCount N H ^ j ≤ ((X+Y) ∩ Set.Icc 1 N).ncard * 2 *
        (4*((N/W)*Nat.totient W))^(j-1) ∧
      primeCount N H ^ j ≤ (X ∩ Set.Icc 1 N).ncard * 2 *
        (4*((N/W)*Nat.totient W))^(j-1) ∧
      (X ∩ Set.Icc 1 N).ncard + j - 1 ≤ ((X+Y) ∩ Set.Icc 1 N).ncard := by
  obtain ⟨A,B,hA,hB,hjB,hl,hg⟩ := prime_grid N H W j hW hWH hHN hdiv hj hc hsize
  have ha : A.Nonempty := by
    apply card_pos.mp
    by_contra he
    rw [Nat.eq_zero_of_not_pos he,zero_mul,zero_mul] at hl
    exact (not_lt_of_ge hl) (Nat.pow_pos hc)
  have hb : B.Nonempty := card_pos.mp (hjB.symm ▸ hj)
  have hB' : B ⊆ Icc 1 N := by
    intro b hb'
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hB hb')
    exact mem_Icc.mpr ⟨h1,h2.trans hHN.le⟩
  obtain ⟨X,Y,hX,hY,hx0,hy0,hcop,hxA,hyB,hxy⟩ :=
    lift_prime_grid A B N H ha hb hA hB' hh hg
  refine ⟨X,Y,hX,hY,hx0,hy0,hcop,?_,?_,?_,?_,?_⟩
  · rw [hyB,Set.ncard_coe_Finset,hjB]
  · rw [hxy]
    intro s hs
    obtain ⟨a,ha',b,hb',rfl⟩ := Finset.mem_add.mp hs
    exact ⟨(hg a ha' b hb').1,(hg a ha' b hb').2.1⟩
  · rw [hxy,Set.ncard_coe_Finset]
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card_add_right hb)))
  · rwa [hxA,Set.ncard_coe_Finset]
  · rw [hxy,hxA,Set.ncard_coe_Finset,Set.ncard_coe_Finset,← hjB]
    exact cauchy_davenport_add_of_linearOrder_isAddCancel ha hb

end Erdos432.Popular

end

/-! ## LiftGeneral -/

section

namespace Erdos432.Popular
open Finset
open scoped Pointwise

/-- Round up to the next complete block of length W and bound the number of
permitted rows using the totient ratio. -/
theorem wheel_rows (N W k : ℕ) (hW : 0 < W) (hWN : W ≤ N)
    (hk : k * Nat.totient W ≤ 2*W) :
    k * coprimeCount N W ≤ 4 * N := by
  let t := N/W + 1
  have lo : N ≤ t * W := by
    rw [show t = N/W + 1 from rfl, Nat.add_mul, one_mul]
    exact (Nat.lt_div_mul_add hW).le
  have hi : t * W ≤ 2 * N := by
    rw [show t = N/W + 1 from rfl, Nat.add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hWN
  have hrows : coprimeCount N W ≤ coprimeCount (t*W) W := by
    apply card_le_card
    intro a ha
    obtain ⟨hI,haW⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans lo⟩,haW⟩
  rw [coprimeCount_of_dvd _ _ (dvd_mul_left W t),Nat.mul_div_cancel _ hW] at hrows
  calc
    _ ≤ k * (t * W.totient) := Nat.mul_le_mul_left _ hrows
    _ = t * (k * W.totient) := Nat.mul_left_comm _ _ _
    _ ≤ t * (2 * W) := Nat.mul_le_mul_left _ hk
    _ = 2 * (t * W) := Nat.mul_left_comm _ _ _
    _ ≤ 4 * N := by omega

/-- The primes in the interval bound each side of the finite grid by translation.
This suffices for the small-prime test even when the interval has length at least H. -/
theorem free_of_few_primes (A B : Finset ℕ) (N H : ℕ)
    (ha : A.Nonempty) (hb : B.Nonempty) (hh : primeCount N H < H)
    (hg : ∀ a ∈ A, ∀ b ∈ B, Nat.Prime (a+b) ∧ H < a+b ∧ a+b ≤ N) :
    ((A : Set ℕ) + (B : Set ℕ)).Pairwise Nat.Coprime ∧ Extend.Free A B := by
  constructor
  · intro x hx y hy hne
    obtain ⟨a,ha',b,hb',rfl⟩ := Set.mem_add.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Set.mem_add.mp hy
    exact (Nat.coprime_primes (hg a ha' b hb').1 (hg c hc d hd).1).mpr hne
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hm (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ B) :
      x+y ∈ (Ioc H N).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Ioc.mpr (hg x hx y hy).2,(hg x hx y hy).1⟩
  have hA : A.card ≤ primeCount N H :=
    card_le_card_of_injOn (fun x => x + b) (fun x hx => hm x hx b hb)
      (fun _ _ _ _ e => Nat.add_right_cancel e)
  have hB : B.card ≤ primeCount N H :=
    card_le_card_of_injOn (fun y => a + y) (fun y hy => hm a ha y hy)
      (fun _ _ _ _ e => Nat.add_left_cancel e)
  apply Extend.free_of_small A B H (by omega) (by omega)
  intro p hp h
  have hn (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ B) :
      (x : ZMod p) ≠ -(y : ZMod p) := by
    intro he
    have hd : p ∣ x + y := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [he])
    exact (ne_of_lt (h.trans_lt (hg x hx y hy).2.1))
      ((Nat.prime_dvd_prime_iff_eq hp (hg x hx y hy).1).mp hd)
  exact ⟨a, -(b : ZMod p), hn a ha b hb, hn a ha, fun x hx => hn x hx b hb⟩
/-- Quantitative one-cutoff construction. The two sets may depend on the cutoff.
The second set has exactly j points through N and all sums through N are primes.
The lower bound counts distinct sums, regardless of their multiplicities. -/
theorem infinite_prime_grid_general (N H W j : ℕ) (hW : 1 ≤ W) (hWH : W ≤ H)
    (hHN : H < N) (hh : primeCount N H < H) (hj : 1 ≤ j)
    (hc : 0 < primeCount N H)
    (hsize : 4*j*coprimeCount N W ≤ (H/W)*primeCount N H) :
    ∃ X Y : Set ℕ, X.Infinite ∧ Y.Infinite ∧ 0 ∉ X ∧ 0 ∉ Y ∧
      (X+Y).Pairwise Nat.Coprime ∧
      (Y ∩ Set.Icc 1 N).ncard = j ∧
      (∀ s ∈ (X+Y) ∩ Set.Icc 1 N, Nat.Prime s ∧ H < s) ∧
      primeCount N H ^ j ≤ ((X+Y) ∩ Set.Icc 1 N).ncard * 2 *
        (4*coprimeCount N W)^(j-1) ∧
      primeCount N H ^ j ≤ (X ∩ Set.Icc 1 N).ncard * 2 *
        (4*coprimeCount N W)^(j-1) ∧
      (X ∩ Set.Icc 1 N).ncard + j - 1 ≤ ((X+Y) ∩ Set.Icc 1 N).ncard := by
  obtain ⟨A,B,hA,hB,hjB,hl,hg⟩ := prime_grid_general N H W j hW hWH hHN hj hc hsize
  have ha : A.Nonempty := by
    apply card_pos.mp
    by_contra he
    rw [Nat.eq_zero_of_not_pos he,zero_mul,zero_mul] at hl
    exact (not_lt_of_ge hl) (Nat.pow_pos hc)
  have hb : B.Nonempty := card_pos.mp (hjB.symm ▸ hj)
  have hB' : B ⊆ Icc 1 N := by
    intro b hb'
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hB hb')
    exact mem_Icc.mpr ⟨h1,h2.trans hHN.le⟩
  obtain ⟨h,hf⟩ := free_of_few_primes A B N H ha hb hh hg
  obtain ⟨X,Y,hX,hY,hcop,hAX,hBY,hx,hy⟩ := Extend.extend A B h hf N
  have clip (D : Finset ℕ) (Z : Set ℕ) (hD : D ⊆ Icc 1 N)
      (hsub : (D : Set ℕ) ⊆ Z) (hnew : ∀ z ∈ Z, z ∉ D → N < z) :
      0 ∉ Z ∧ Z ∩ Set.Icc 1 N = (D : Set ℕ) := by
    have hback (z : ℕ) (hz : z ∈ Z) (hle : z ≤ N) : z ∈ D :=
      by_contra (fun h => (not_lt_of_ge hle) (hnew z hz h))
    refine ⟨fun he => ?_, Set.Subset.antisymm (fun z hz => hback z hz.1 hz.2.2)
      (fun z hz => ⟨hsub hz,mem_Icc.mp (hD hz)⟩)⟩
    exact Nat.not_succ_le_zero 0 (mem_Icc.mp (hD (hback 0 he (Nat.zero_le N)))).1
  obtain ⟨hx0,hxA⟩ := clip A X hA hAX hx
  obtain ⟨hy0,hyB⟩ := clip B Y hB' hBY hy
  have hxy : (X+Y) ∩ Set.Icc 1 N = (↑(A+B) : Set ℕ) := by
    ext s
    constructor
    · rintro ⟨hs,_,hsN⟩
      obtain ⟨a,ha',b,hb',rfl⟩ := Set.mem_add.mp hs
      have haA : a ∈ A := by_contra fun ha₀ => (not_lt_of_ge
        ((Nat.le_add_right a b).trans hsN)) (hx a ha' ha₀)
      have hbB : b ∈ B := by_contra fun hb₀ => (not_lt_of_ge
        ((Nat.le_add_left b a).trans hsN)) (hy b hb' hb₀)
      exact Finset.mem_add.mpr ⟨a,haA,b,hbB,rfl⟩
    · intro hs
      obtain ⟨a,ha',b,hb',rfl⟩ := Finset.mem_add.mp hs
      obtain ⟨hp,_,hle⟩ := hg a ha' b hb'
      exact ⟨Set.add_mem_add (hAX ha') (hBY hb'),hp.pos,hle⟩
  refine ⟨X,Y,hX,hY,hx0,hy0,hcop,?_,?_,?_,?_,?_⟩
  · rw [hyB,Set.ncard_coe_Finset,hjB]
  · rw [hxy]
    intro s hs
    obtain ⟨a,ha',b,hb',rfl⟩ := Finset.mem_add.mp hs
    exact ⟨(hg a ha' b hb').1,(hg a ha' b hb').2.1⟩
  · rw [hxy,Set.ncard_coe_Finset]
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card_add_right hb)))
  · rwa [hxA,Set.ncard_coe_Finset]
  · rw [hxy,hxA,Set.ncard_coe_Finset,Set.ncard_coe_Finset,← hjB]
    exact cauchy_davenport_add_of_linearOrder_isAddCancel ha hb

end Erdos432.Popular

end

/-! ## High -/

section

/-!
# Many primes above a movable threshold

The binomial argument for the elementary lower bound is taken from this
project's earlier PrimeLower proof. No asymptotic estimate for primes is used.
-/

namespace Erdos432.Popular

open Finset

def primesTo (H : ℕ) : Finset ℕ := (Finset.range (H + 1)).filter Nat.Prime

@[simp] theorem mem_primesTo {H p : ℕ} : p ∈ primesTo H ↔ p ≤ H ∧ p.Prime := by
  simp [primesTo, Nat.lt_succ_iff]

private def commonMultiple (n : ℕ) := ∏ p ∈ primesTo n, p ^ Nat.log p n

private lemma commonMultiple_dvd (n a : ℕ) (ha : 0 < a) (hu : a ≤ n) :
    a ∣ commonMultiple n := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha1 : a = 1
    · rw [ha1]
      exact one_dvd _
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha1
    have hpn := (Nat.le_of_dvd ha hpa).trans hu
    let k := Nat.findGreatest (fun j => p ^ j ∣ a) (Nat.log p n)
    have hple : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
    have kpos : 1 ≤ k := Nat.le_findGreatest (P := fun j => p ^ j ∣ a) hple (by simpa using hpa)
    have hk : p ^ k ∣ a := Nat.findGreatest_spec (P := fun j => p ^ j ∣ a) hple (by simpa using hpa)
    have hmax : ¬ p ^ (k+1) ∣ a := by
      intro h
      have hlog := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd ha h).trans hu)
      have hh : k+1 ≤ k := Nat.le_findGreatest hlog h
      omega
    have hpr : ¬ p ∣ a / p ^ k := by
      intro h
      apply hmax
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left _ h).trans (Nat.mul_div_cancel' hk).dvd
    have hc := hp.coprime_pow_of_not_dvd (m := k) hpr
    have hpk : 1 < p ^ k := by
      simpa using Nat.pow_lt_pow_right hp.one_lt (show 0 < k from kpos)
    have hlt := Nat.div_lt_self ha hpk
    have h₁ := ih _ hlt (Nat.div_pos (Nat.le_of_dvd ha hk) (Nat.pow_pos hp.pos)) (hlt.le.trans hu)
    have h₂ : p ^ k ∣ commonMultiple n := by
      apply (Nat.pow_dvd_pow p (show k ≤ Nat.log p n from Nat.findGreatest_le _)).trans
      exact Finset.dvd_prod_of_mem (fun p => p ^ Nat.log p n) (mem_primesTo.mpr ⟨hpn,hp⟩)
    simpa only [Nat.div_mul_cancel hk] using hc.mul_dvd_of_dvd_of_dvd h₁ h₂

private lemma binomial_dvd {M : ℕ} (k n : ℕ) (hk : k ≤ n)
    (hm : ∀ a, 0 < a → a ≤ n+1 → a ∣ M) :
    (n+1) * n.choose k ∣ M := by
  induction k generalizing n with
  | zero => simpa using hm (n+1) (Nat.succ_pos n) le_rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hprev := ih n (by omega) (fun a h₁ h₂ => hm a h₁ (by omega))
      have hcur := ih (n+1) (by omega) hm
      let B := (k+1) * ((n+2) * (n+1).choose (k+1))
      have hB : B = (n+1-k) * ((n+2) * (n+1).choose k) := by
        calc
          B = (n+2) * ((n+1).choose (k+1) * (k+1)) := by unfold B; ring
          _ = _ := by rw [Nat.choose_succ_right_eq]; ring
      have hB' : B = (n+2) * ((n+1) * n.choose k) := by
        rw [hB, Nat.mul_comm (n+1) (n.choose k), Nat.choose_mul_succ_eq]
        ring
      have h₁ : B ∣ (n+2) * M := hB' ▸ Nat.mul_dvd_mul_left _ hprev
      have h₂ : B ∣ (n+1-k) * M := hB ▸ Nat.mul_dvd_mul_left _ hcur
      have hd := Nat.dvd_sub h₁ h₂
      rw [← Nat.sub_mul, show n+2-(n+1-k) = k+1 by omega] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos k) hd

theorem prime_power_lower (n : ℕ) : 2^n ≤ (n+1)^(primesTo (n+1)).card := by
  let M := commonMultiple (n+1)
  have hp : 0 < M := by
    apply Finset.prod_pos
    exact fun p h => Nat.pow_pos (mem_primesTo.mp h).2.pos
  have hb : (n+1)*2^n ≤ (n+1)*M := by
    rw [← Nat.sum_range_choose, Finset.mul_sum]
    have h := Finset.sum_le_card_nsmul (Finset.range (n+1))
        (fun k => (n+1) * n.choose k) M (fun k hk =>
          Nat.le_of_dvd hp (binomial_dvd k n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            (commonMultiple_dvd (n+1))))
    simpa using h
  apply (Nat.le_of_mul_le_mul_left hb (Nat.succ_pos n)).trans
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p _ => Nat.pow_log_le_self p (Nat.succ_ne_zero _))

private lemma parity_bound (N : ℕ) :
    (primesTo N).card ≤ N / 2 + 1 := by
  rw [← card_range (N/2+1)]
  apply card_le_card_of_injOn (fun p => if p = 2 then 0 else p / 2)
  · intro p hp
    have hle := (mem_primesTo.mp hp).1
    apply mem_range.mpr
    split <;> omega
  · intro p hp q hq he
    have hp1 := (mem_primesTo.mp hp).2
    have hq1 := (mem_primesTo.mp hq).2
    have ht := hp1.two_le
    have ht' := hq1.two_le
    have ho := hp1.eq_two_or_odd
    have ho' := hq1.eq_two_or_odd
    dsimp only at he
    split at he <;> split at he <;> omega

private lemma prime_partition (N H : ℕ) (hle : H ≤ N) :
    (primesTo N).card = (primesTo H).card + primeCount N H := by
  have hs : primesTo N = primesTo H ∪ (Ioc H N).filter Nat.Prime := by
    ext p
    simp only [mem_primesTo,mem_union,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨hp,hpr⟩
      rcases le_or_gt p H with h | h
      · exact Or.inl ⟨h,hpr⟩
      · exact Or.inr ⟨⟨h,hp⟩,hpr⟩
    · rintro (⟨hp,hpr⟩|⟨⟨_,hp⟩,hpr⟩)
      · exact ⟨hp.trans hle,hpr⟩
      · exact ⟨hp,hpr⟩
  have hd : Disjoint (primesTo H) ((Ioc H N).filter Nat.Prime) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (mem_primesTo.mp hp).1) (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [hs,card_union_of_disjoint hd]
  rfl

/-- Taking H equal to the number of primes up to N leaves enough primes in
(H,N] while placing their count strictly below H. -/
theorem high (N t : ℕ) (ht : 1 ≤ t) (hN : 128*t ≤ N) (hu : N ≤ 2^(16*t)) :
    ∃ H : ℕ, H < N ∧ N ≤ 128*t*H ∧ N ≤ 128*t*primeCount N H ∧ primeCount N H < H := by
  let H := (primesTo N).card
  have hsmall : H < N := by
    have h := parity_bound N
    unfold H
    omega
  have hpow : 2^(N-1) ≤ N^H := by
    have h := prime_power_lower (N-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h
    exact h
  have hb : N - 1 ≤ (16*t)*H := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact hpow.trans (Nat.pow_le_pow_left hu H)
  have hsize : N ≤ 32*t*H := by
    rw [show 32*t*H = 2*((16*t)*H) by ring]
    omega
  have hfour : 4 ≤ H := by
    apply Nat.le_of_mul_le_mul_left (c := 32*t) _ (by omega)
    rw [show 32*t*4 = 128*t by ring]
    exact hN.trans hsize
  have hsplit : H = (primesTo H).card + primeCount N H := prime_partition N H hsmall.le
  have hpos : 0 < (primesTo H).card :=
    card_pos.mpr ⟨2,mem_primesTo.mpr ⟨by omega,Nat.prime_two⟩⟩
  have hhalf := parity_bound H
  have hcount : H ≤ 4*primeCount N H := by omega
  refine ⟨H,hsmall,?_,?_,by omega⟩
  · exact hsize.trans (Nat.mul_le_mul_right _ (by omega))
  · calc
      N ≤ 32*t*H := hsize
      _ ≤ 32*t*(4*primeCount N H) := Nat.mul_le_mul_left _ hcount
      _ = _ := by ring

end Erdos432.Popular

end

/-! ## Wheel -/

section

/-!
An explicit modulus with a small proportion of reduced residues.
Use dyadic blocks of divisors of the factorial and count reduced residue
classes under the reduction map to each complementary divisor.
-/

namespace Erdos432.Popular

open Finset

private theorem count_blocks (k a : ℕ) :
    ((Ico 0 (k*a)).filter a.Coprime).card = k * a.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Ico_union_Ico_eq_Ico (Nat.zero_le (k*a)) (Nat.le_add_right _ _),
      filter_union, card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient, Nat.succ_mul]
    exact (Ico_disjoint_Ico_consecutive _ _ _).mono (filter_subset _ _) (filter_subset _ _)

private theorem reduce (W d : ℕ) (hd : d ∣ W) :
    W.totient ≤ d * (W/d).totient := by
  rw [← count_blocks, Nat.mul_div_cancel' hd, Nat.totient_eq_card_coprime, range_eq_Ico]
  apply card_le_card
  intro n hn
  obtain ⟨h, hc⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h, Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hd) hc⟩

private theorem dyadic (W a : ℕ) (ha : 0 < a) (hd : ∀ d ∈ Ico a (a*2), d ∣ W) :
    W.totient ≤ 2 * (∑ d ∈ Ico a (a*2), (W/d).totient) := by
  refine Nat.le_of_mul_le_mul_left ?_ ha
  calc
    a * W.totient = ∑ _d ∈ Ico a (a*2), W.totient := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.card_Ico, show a*2-a = a by omega]
    _ ≤ ∑ d ∈ Ico a (a*2), (a*2) * (W/d).totient := by
      exact sum_le_sum fun d h => (reduce W d (hd d h)).trans
        (Nat.mul_le_mul_right _ (mem_Ico.mp h).2.le)
    _ = _ := by rw [← mul_sum, Nat.mul_assoc]

private theorem harmonic (W k : ℕ) (hd : ∀ d ∈ Ico 1 (2^k), d ∣ W) :
    k * W.totient ≤ 2 * (∑ d ∈ Ico 1 (2^k), (W/d).totient) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ] at hd ⊢
    have h1 := ih (fun d h => hd d (mem_Ico.mpr
      ⟨(mem_Ico.mp h).1, (mem_Ico.mp h).2.trans_le (by omega)⟩))
    have h2 := dyadic W (2^k) hp (fun d h => hd d (mem_Ico.mpr
      ⟨hp.trans (mem_Ico.mp h).1, (mem_Ico.mp h).2⟩))
    rw [Nat.succ_mul, ← sum_Ico_consecutive _ hp (by omega), Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- A positive modulus W up to the stated double exponential bound, with
at most a proportion 2/k of reduced residues for k positive. -/
theorem wheel (k : ℕ) : ∃ W : ℕ, 0 < W ∧ W ≤ 2^(4^k) ∧ k * Nat.totient W ≤ 2*W := by
  let W := (2^k).factorial
  have hw : 0 < W := Nat.factorial_pos _
  have hd : ∀ d ∈ Ico 1 (2^k), d ∣ W := fun d h =>
    Nat.dvd_factorial (mem_Ico.mp h).1 (mem_Ico.mp h).2.le
  refine ⟨W, hw, ?_, ?_⟩
  · calc
      W ≤ (2^k)^(2^k) := Nat.factorial_le_pow _
      _ = 2^(k * 2^k) := (pow_mul _ _ _).symm
      _ ≤ 2^(2^k * 2^k) := Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
      _ = 2^(4^k) := by rw [← mul_pow]; rfl
  · have hsub : Ico 1 (2^k) ⊆ W.divisors := fun d h =>
      Nat.mem_divisors.mpr ⟨hd d h, hw.ne'⟩
    refine (harmonic W k hd).trans (Nat.mul_le_mul_left _ ?_)
    calc
      _ ≤ ∑ d ∈ W.divisors, (W/d).totient :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = W := (Nat.sum_div_divisors W Nat.totient).trans (Nat.sum_totient W)

end Erdos432.Popular

end

/-! ## Scale -/

section

/-! Integer estimates for the population lower bound. -/
namespace Erdos432.Popular

theorem scale_budget (k j t N W : ℕ) (hk : 5 ≤ k) (hj : j ≤ k) (ht : t = 4^k)
    (hn : 2^(4*t) ≤ N) (hw : W ≤ 2^t) :
    128*t ≤ N ∧ 2*(128*t)*W ≤ N ∧ 8*j*(128*t)^2*W ≤ N ∧
      j * 2 * 16^(j-1) * (128*t)^j ≤ N := by
  have hp : 11*k ≤ 4^k := by
    clear hj ht
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hq : k*k ≤ 4^k := by
    have ha := Nat.lt_two_pow_self (n := k)
    calc
      _ ≤ 2^k*2^k := Nat.mul_le_mul ha.le ha.le
      _ = 4^k := by rw [← mul_pow]; rfl
  have ht' : 4^k = 2^(2*k) := by rw [pow_mul]; rfl
  have htk : 11+2*k ≤ t := by omega
  have hp' : 2048*t ≤ 2^t := by
    rw [show 2048*t = 2^(11+2*k) by rw [ht, ht',pow_add]; rfl]
    exact Nat.pow_le_pow_right (by decide) htk
  have h128 : 128*t ≤ 2^t := by omega
  have hj' : 8*j ≤ 2^t := by omega
  have ht2 : 2 ≤ 2^t := by omega
  have hs : 2^t * 2^t * 2^t * 2^t ≤ N := by
    rw [← pow_add, ← pow_add, ← pow_add, show t+t+t+t = 4*t by omega]
    exact hn
  refine ⟨h128.trans ((Nat.pow_le_pow_right (by decide) (by omega : t ≤ 4*t)).trans hn),
    ?_, ?_, ?_⟩
  · apply le_trans _ hs
    have hl := Nat.mul_le_mul (Nat.mul_le_mul ht2 h128) hw
    exact hl.trans (Nat.le_mul_of_pos_right _ (by omega))
  · apply le_trans _ hs
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hj' h128) h128) hw
  · have hpow : (2048*t)^j ≤ 2^(3*t) := by
      rw [show 2048*t = 2^(11+2*k) by rw [ht, ht', pow_add]; rfl, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.mul_le_mul_left (11+2*k) hj
      nlinarith
    calc
      _ ≤ j * 2 * 16^j * (128*t)^j := by gcongr <;> omega
      _ = j * 2 * (2048*t)^j := by rw [mul_assoc (j*2), ← mul_pow, ← mul_assoc]; rfl
      _ ≤ 2^t * 2^(3*t) := Nat.mul_le_mul (by omega) hpow
      _ = 2^(4*t) := by rw [← pow_add]; congr 1; omega
      _ ≤ N := hn

theorem grid_budget (j N H C W M D : ℕ)
    (hn : 0 < N) (hd : 0 < D) (hw : 0 < W) (hm : M ≤ N)
    (hs : 2*D*W ≤ N) (ht : 8*j*D^2*W ≤ N)
    (hh : N ≤ D*H) (hc : N ≤ D*C) :
    W ≤ H ∧ 0 < C ∧ 4*j*M ≤ H/W*C := by
  have hw' : W ≤ H := Nat.le_of_mul_le_mul_left
    (show D*W ≤ D*H by rw [mul_assoc] at hs; omega) hd
  have hq : W ≤ W*(H/W) := Nat.le_mul_of_pos_right _ (Nat.div_pos hw' hw)
  have hf : H ≤ 2*(W*(H/W)) := by
    have := Nat.div_add_mod H W
    have := Nat.mod_lt H hw
    omega
  refine ⟨hw', Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hc; omega, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := 2*D^2*W) _ (by positivity)
  calc
    _ = (8*j*D^2*W)*M := by ring
    _ ≤ N*N := Nat.mul_le_mul ht hm
    _ ≤ D*H*(D*C) := Nat.mul_le_mul hh hc
    _ ≤ D*(2*(W*(H/W)))*(D*C) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
    _ = _ := by ring

theorem scale_bound (k j N M C D S : ℕ) (hj : 1 ≤ j) (hn : 0 < N)
    (hc : N ≤ D*C) (hm : k*M ≤ 4*N)
    (h : C^j ≤ S * 2 * (4*M)^(j-1)) :
    N*k^(j-1) ≤ S * 2 * 16^(j-1) * D^j := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn (j-1))
  calc
    _ = (N * N^(j-1)) * k^(j-1) := by ring
    _ = N^j * k^(j-1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
    _ ≤ (D*C)^j * k^(j-1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ ≤ D^j * (S * 2 * (4*M)^(j-1)) * k^(j-1) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = D^j * (S*2) * (4*(k*M))^(j-1) := by
      rw [show 4*(k*M) = 4*M*k by ring, mul_pow (4*M)]; ring
    _ ≤ D^j * (S*2) * (4*(4*N))^(j-1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hm) _)
    _ = _ := by rw [show 4*(4*N) = 16*N by ring, mul_pow 16]; ring

end Erdos432.Popular

end

/-! ## Bands -/

section

/-! Coverage by consecutive half-open intervals of exponential scales. -/

namespace Erdos432.Popular

private theorem index_le {i N : ℕ} (h : 2^(4*4^i) ≤ N) : i ≤ N := by
  calc
    i ≤ 4^i := (Nat.lt_pow_self (by decide : 1 < (4 : ℕ))).le
    _ ≤ 4*4^i := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ 2^(4*4^i) := Nat.lt_two_pow_self.le
    _ ≤ N := h

/-- Select the greatest admissible index, including exact left endpoints. -/
theorem bands_maximal (j N : ℕ) (h : 2^(4*4^(max 5 j)) ≤ N) :
    ∃ k : ℕ, max 5 j ≤ k ∧ 2^(4*4^k) ≤ N ∧ N < 2^(16*4^k) ∧
      ∀ i : ℕ, 2^(4*4^i) ≤ N → i ≤ k := by
  let P := fun i : ℕ => 2^(4*4^i) ≤ N
  let k := Nat.findGreatest P N
  have hmax (i : ℕ) (hi : 2^(4*4^i) ≤ N) : i ≤ k :=
    Nat.le_findGreatest (P := P) (index_le hi) hi
  have hk : P k := Nat.findGreatest_spec (P := P) (index_le h) h
  refine ⟨k,hmax _ h,hk,?_,hmax⟩
  apply lt_of_not_ge
  intro hu
  have hnext : 2^(4*4^(k+1)) ≤ N := by
    rw [show 4*4^(k+1) = 16*4^k by rw [pow_succ]; ring]
    exact hu
  exact (Nat.not_succ_le_self k) (hmax (k+1) hnext)

/-- The right endpoint of a band is the left endpoint of the next one. -/
theorem bands_strict (j N : ℕ) (h : 2^(4*4^(max 5 j)) ≤ N) :
    ∃ k : ℕ, 5 ≤ k ∧ j ≤ k ∧ 2^(4*4^k) ≤ N ∧ N < 2^(16*4^k) := by
  obtain ⟨k,hk,hl,hu,_⟩ := bands_maximal j N h
  exact ⟨k,(max_le_iff.mp hk).1,(max_le_iff.mp hk).2,hl,hu⟩

theorem bands (j N : ℕ) (h : 2^(4*4^(max 5 j)) ≤ N) :
    ∃ k : ℕ, 5 ≤ k ∧ j ≤ k ∧ 2^(4*4^k) ≤ N ∧ N ≤ 2^(16*4^k) := by
  obtain ⟨k,h5,hj,hl,hu⟩ := bands_strict j N h
  exact ⟨k,h5,hj,hl,hu.le⟩

end Erdos432.Popular

end

/-! ## SharpLower -/

section

namespace Erdos432.Popular
open Finset
open scoped Pointwise

/-- At every scale in this band there is an admissible pair of infinite
positive summands. The pair can depend on both the cutoff and j. -/
theorem sharp_lower_band (N k j : ℕ) (hk : 5 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hl : 2^(4*4^k) ≤ N) (hu : N ≤ 2^(16*4^k)) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (A+B).Pairwise Nat.Coprime ∧
      (B ∩ Set.Icc 1 N).ncard = j ∧ j ≤ (A ∩ Set.Icc 1 N).ncard ∧
      (∀ s ∈ (A+B) ∩ Set.Icc 1 N, Nat.Prime s) ∧
      N*k^(j-1) ≤ ((A+B) ∩ Set.Icc 1 N).ncard * 2 * 16^(j-1) * (128*4^k)^j ∧
      N*k^(j-1) ≤ (A ∩ Set.Icc 1 N).ncard * 2 * 16^(j-1) * (128*4^k)^j := by
  obtain ⟨W,hw,hw',hφ⟩ := wheel k
  obtain ⟨hn,hs,ht,hj'⟩ := scale_budget k j (4^k) N W hk hjk rfl hl hw'
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  obtain ⟨H,hHN,hH,hC,hCH⟩ := high N (4^k) (show 0 < 4^k by positivity) hn hu
  have hm : coprimeCount N W ≤ N := by
    have h := card_le_card (filter_subset W.Coprime (Icc 1 N))
    simpa [coprimeCount,Nat.card_Icc] using h
  obtain ⟨hWH,hpos,hsize⟩ := grid_budget j N H (primeCount N H) W (coprimeCount N W)
    (128*4^k) hn' (by positivity) hw hm hs ht hH hC
  have hr := wheel_rows N W k hw (hWH.trans hHN.le) hφ
  obtain ⟨A,B,hA,hB,hA0,hB0,hcop,hjB,hpr,hS,hcard,_⟩ :=
    infinite_prime_grid_general N H W j hw hWH hHN hCH hj hpos hsize
  have ha := scale_bound k j N _ _ _ _ hj hn' hC hr hcard
  refine ⟨A,B,hA,hB,hA0,hB0,hcop,hjB,?_,fun s h => (hpr s h).1,
    scale_bound k j N _ _ _ _ hj hn' hC hr hS,ha⟩
  have hle : N ≤ N*k^(j-1) := Nat.le_mul_of_pos_right _ (by positivity)
  have hmul := hj'.trans (hle.trans ha)
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hmul (by positivity))
      (by positivity)) (by decide)

/-- A one-cutoff lower bound valid for every N past an explicit threshold. -/
theorem sharp_lower (N j : ℕ) (hj : 1 ≤ j) (h : 2^(4*4^(max 5 j)) ≤ N) :
    ∃ k : ℕ, 5 ≤ k ∧ j ≤ k ∧ 2^(4*4^k) ≤ N ∧ N < 2^(16*4^k) ∧
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (A+B).Pairwise Nat.Coprime ∧
      (B ∩ Set.Icc 1 N).ncard = j ∧ j ≤ (A ∩ Set.Icc 1 N).ncard ∧
      (∀ s ∈ (A+B) ∩ Set.Icc 1 N, Nat.Prime s) ∧
      N*k^(j-1) ≤ ((A+B) ∩ Set.Icc 1 N).ncard * 2 * 16^(j-1) * (128*4^k)^j ∧
      N*k^(j-1) ≤ (A ∩ Set.Icc 1 N).ncard * 2 * 16^(j-1) * (128*4^k)^j := by
  obtain ⟨k,hk,hjk,hl,hu⟩ := bands_strict j N h
  exact ⟨k,hk,hjk,hl,hu,sharp_lower_band N k j hk hj hjk hl hu.le⟩

end Erdos432.Popular

end

/-! ## LogBound -/

section

/-!
# Explicit lower bounds with natural logarithms

The integer grid estimate is converted into a real inequality separately
for the size of the first summand and for the number of distinct sums.
-/

namespace Erdos432.Popular

open scoped Pointwise

private theorem log_controls (N k : ℕ) (hk : 5 ≤ k)
    (hl : 2^(4*4^k) ≤ N) (hu : N < 2^(16*4^k)) :
    1 ≤ Real.log N ∧
    2 * (128 * (4 : ℝ)^k) ≤ 128 * Real.log N ∧
    Real.log (Real.log N) * (16 * (128 * (4 : ℝ)^k)) ≤
      (k : ℝ) * (1536 * Real.log N) := by
  have h2l : (1 : ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have h2u : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h2 : 0 ≤ Real.log 2 := by linarith
  have hlo : (4 : ℝ) * 4^k * Real.log 2 ≤ Real.log N := by
    have hh : (2 : ℝ)^(4*4^k) ≤ N := by exact_mod_cast hl
    have hw := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at hw
    push_cast at hw
    exact hw
  have hscale : 2 * (4 : ℝ)^k ≤ Real.log N := by
    linarith only [hlo, mul_le_mul_of_nonneg_left h2l (show (0 : ℝ) ≤ 4^k by positivity)]
  have h4 : (1 : ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have hL : 1 ≤ Real.log N := by linarith
  have hLpos : 0 < Real.log N := by linarith
  have huL : Real.log N ≤ 16 * (4 : ℝ)^k := by
    have hN : 0 < N := lt_of_lt_of_le (by positivity) hl
    have hh : (N : ℝ) ≤ 2^(16*4^k) := by exact_mod_cast hu.le
    have hw := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at hw
    push_cast at hw
    exact hw.trans (mul_le_of_le_one_right (by positivity) h2u)
  have hell : Real.log (Real.log N) ≤ 3 * k * Real.log 2 := by
    apply (Real.log_le_log hLpos huL).trans
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
    have h4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [h16,h4']
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    linarith only [mul_le_mul_of_nonneg_right hk' h2]
  refine ⟨hL, by linarith only [hscale], ?_⟩
  calc
    _ ≤ 3 * k * Real.log 2 * (16 * (128 * (4 : ℝ)^k)) :=
      mul_le_mul_of_nonneg_right hell (by positivity)
    _ = (k : ℝ) * 1536 * (4 * 4^k * Real.log 2) := by ring
    _ ≤ (k : ℝ) * 1536 * Real.log N := mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = _ := by ring

/-- Convert the integer estimate in a band to its natural logarithm form. -/
theorem log_bound (N k j S : ℕ) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hl : 2^(4*4^k) ≤ N) (hu : N < 2^(16*4^k))
    (h : N*k^(j-1) ≤ S * 2 * 16^(j-1) * (128*4^k)^j) :
    (N : ℝ) / (128 * Real.log N) * (Real.log (Real.log N) / (1536 * Real.log N))^(j-1)
      ≤ S := by
  obtain ⟨hL,hD,hkL⟩ := log_controls N k hk hl hu
  let D := 128 * (4 : ℝ)^k
  have hDpos : 0 < D := by unfold D; positivity
  have hLpos : 0 < Real.log N := by linarith
  have hell : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hL
  have h₁ : (N : ℝ) / (128 * Real.log N) ≤ N / (2 * D) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hD
  have h₂ : Real.log (Real.log N) / (1536 * Real.log N) ≤ (k : ℝ) / (16 * D) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr hkL
  have hr : (N : ℝ)*k^(j-1) ≤ S * 2 * (16 : ℝ)^(j-1) * D^j := by
    unfold D
    exact_mod_cast h
  have hpow : D^(j-1) * D = D^j := by rw [← pow_succ, Nat.sub_add_cancel hj]
  calc
    _ ≤ (N : ℝ) / (2 * D) * ((k : ℝ) / (16 * D))^(j-1) :=
      mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)
    _ ≤ S := by
      rw [div_pow,div_mul_div_comm, div_le_iff₀ (by positivity),mul_pow]
      exact hr.trans_eq (by rw [← hpow]; ring)

/-- At every eligible cutoff, an admissible infinite pair with the stated
natural logarithm lower bounds on distinct sums and on the larger summand.
The pair may depend on N and j. -/
theorem log_lower (N j : ℕ) (hj : 1 ≤ j) (h : 2^(4*4^(max 5 j)) ≤ N) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (A+B).Pairwise Nat.Coprime ∧
      (B ∩ Set.Icc 1 N).ncard = j ∧ j ≤ (A ∩ Set.Icc 1 N).ncard ∧
      (∀ s ∈ (A+B) ∩ Set.Icc 1 N, Nat.Prime s) ∧
      (N : ℝ) / (128 * Real.log N) * (Real.log (Real.log N) / (1536 * Real.log N))^(j-1)
        ≤ ((A+B) ∩ Set.Icc 1 N).ncard ∧
      (N : ℝ) / (128 * Real.log N) * (Real.log (Real.log N) / (1536 * Real.log N))^(j-1)
        ≤ (A ∩ Set.Icc 1 N).ncard := by
  obtain ⟨k,hk,_,hl,hu,A,B,hA,hB,hA0,hB0,hcop,hjB,hjA,hpr,hS,hcard⟩ :=
    sharp_lower N j hj h
  exact ⟨A,B,hA,hB,hA0,hB0,hcop,hjB,hjA,hpr,
    log_bound N k j _ hk hj hl hu hS,log_bound N k j _ hk hj hl hu hcard⟩

end Erdos432.Popular

end

end

/-! ## Char -/

section

namespace Erdos432.Large
open Finset
open scoped ComplexConjugate

noncomputable def e (z : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
noncomputable def wave (A : Finset ℕ) (z : ℝ) : ℂ := ∑ a ∈ A, e ((a : ℝ) * z)

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem e_norm (x : ℝ) : ‖e x‖ = 1 := by
  have hx : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold e
    push_cast
    congr 1
    ring
  rw [hx,Complex.norm_exp_ofReal_mul_I]

theorem e_nat (n : ℕ) : e n = 1 := by
  unfold e
  rw [Complex.ofReal_natCast, mul_comm, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

theorem e_mul_nat_add (a : ℕ) (x : ℝ) : e ((a : ℝ)*(x+1)) = e ((a : ℝ)*x) := by
  rw [mul_add,mul_one,e_add,e_nat,mul_one]

theorem e_conj (x : ℝ) : conj (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  simp [Complex.conj_I, map_ofNat]

theorem e_sub (x y : ℝ) : e (x-y) = e x * conj (e y) := by
  rw [sub_eq_add_neg,e_add,e_conj]

theorem e_pow (x : ℝ) (n : ℕ) : e x ^ n = e (x * n) := by
  unfold e
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

theorem e_int (n : ℤ) : e n = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨n, by rw [Complex.ofReal_intCast,mul_comm]⟩

private theorem e_int_div (a : ℤ) (D : ℕ) (hD : 0 < D) :
    e ((a : ℝ) / D) = 1 ↔ (D : ℤ) ∣ a := by
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  constructor
  · intro h
    obtain ⟨n,he⟩ := Complex.exp_eq_one_iff.mp h
    have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hneq : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
    have hq : (a : ℝ) / D = (n : ℝ) := by
      apply Complex.ofReal_injective
      apply mul_left_cancel₀ hneq
      rw [he,Complex.ofReal_intCast,mul_comm]
    have hf : (a : ℝ) = D * (n : ℝ) := by rw [mul_comm]; exact (div_eq_iff hn).mp hq
    exact ⟨n, by exact_mod_cast hf⟩
  · rintro ⟨m,rfl⟩
    push_cast
    rw [mul_div_cancel_left₀ _ hn, e_int]

theorem char_sum_int (D : ℕ) (a : ℤ) (hD : 0 < D) :
    (∑ r ∈ range D, e ((a : ℝ) * ((r : ℝ) / D))) =
      if (D : ℤ) ∣ a then (D : ℂ) else 0 := by
  have he : (∑ r ∈ range D, e ((a : ℝ) * ((r : ℝ) / D))) =
      ∑ r ∈ range D, e ((a : ℝ) / D) ^ r := by
    apply sum_congr rfl
    intro r _
    rw [e_pow, ← mul_div_assoc, div_mul_eq_mul_div]
  rw [he]
  split_ifs with h
  · simp [(e_int_div a D hD).mpr h]
  · rw [geom_sum_eq (mt (e_int_div a D hD).mp h), e_pow,
      div_mul_cancel₀ _ (show (D : ℝ) ≠ 0 by exact_mod_cast hD.ne'), e_int, sub_self, zero_div]

theorem char_sum (D a : ℕ) (hD : 0 < D) :
    (∑ r ∈ range D, e ((a : ℝ) * ((r : ℝ) / D))) =
      if D ∣ a then (D : ℂ) else 0 := by
  simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using char_sum_int D a hD

theorem char_pair (D a b : ℕ) (hD : 0 < D) :
    (∑ r ∈ Finset.range D, e ((a : ℝ) * ((r : ℝ) / D)) * starRingEnd ℂ (e ((b : ℝ) * ((r : ℝ) / D)))) =
      if a ≡ b [MOD D] then (D : ℂ) else 0 := by
  have he : (D : ℤ) ∣ (a : ℤ) - b ↔ a ≡ b [MOD D] := by
    rw [← Nat.modEq_iff_dvd]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have h := char_sum_int D ((a : ℤ) - b) hD
  simpa only [he, Int.cast_sub, Int.cast_natCast, sub_mul, e_sub] using h

/-- Parseval on a full D-point grid for arbitrary complex coefficients.
No two frequencies in [0,X] coincide modulo D when D exceeds X. -/
theorem parseval_weighted (D X : ℕ) (A : Finset ℕ) (hd : X < D)
    (ha : ∀ a ∈ A, a ≤ X) (c : ℕ → ℂ) :
    (∑ i ∈ range D, ‖∑ a ∈ A, c a * e ((a : ℝ)*((i : ℝ)/D))‖^2) =
      (D : ℝ) * ∑ a ∈ A, ‖c a‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha' => ?_
  rw [sum_comm]
  have hterm (b : ℕ) (hb : b ∈ A) :
      (∑ i ∈ range D, c a * e ((a : ℝ)*((i : ℝ)/D)) *
        conj (c b * e ((b : ℝ)*((i : ℝ)/D)))) =
        if a = b then (D : ℂ) * (c a * conj (c a)) else 0 := by
    have he : (a ≡ b [MOD D]) ↔ a = b :=
      ⟨fun h => h.eq_of_lt_of_lt ((ha a ha').trans_lt hd) ((ha b hb).trans_lt hd),
       by rintro rfl; exact Nat.ModEq.refl _⟩
    calc
      _ = (c a * conj (c b)) * (∑ i ∈ range D, e ((a : ℝ)*((i : ℝ)/D)) *
          conj (e ((b : ℝ)*((i : ℝ)/D)))) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [map_mul]
        ring
      _ = _ := by
        rw [char_pair D a b (by omega), if_congr he rfl rfl]
        split_ifs with h
        · rw [h, mul_comm]
        · rw [mul_zero]
  rw [sum_congr rfl hterm]
  simp [ha']

theorem parseval_grid (D X : ℕ) (A : Finset ℕ) (hd : X < D) (ha : ∀ a ∈ A, a ≤ X) :
    (∑ i ∈ Finset.range D, ‖wave A ((i : ℝ) / D)‖^2) = (D : ℝ)*A.card := by
  simpa [wave] using parseval_weighted D X A hd ha (fun _ => 1)

theorem e_lipschitz_zero {x : ℝ} (hx : 0 ≤ x) : ‖e x - 1‖ ≤ 8*x := by
  let c : ℂ := 2 * Real.pi * Complex.I * x
  have hder (y : ℝ) : HasDerivAt (fun t : ℝ => e (x*t)) (e (x*y) * c) y := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y))
    simpa only [e,c,Complex.ofReal_mul,mul_assoc,mul_one] using (h.const_mul c).cexp
  have hbc : ‖c‖ ≤ 8*x := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    unfold c
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_of_nonneg hx,
      Complex.norm_of_nonneg Real.pi_pos.le, h2, mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_le_four]) hx
  have hnorm (y : ℝ) (_ : y ∈ Set.Ico (0 : ℝ) 1) : ‖e (x*y) * c‖ ≤ 8*x := by
    rw [norm_mul, e_norm, one_mul]
    exact hbc
  have h0 : e 0 = 1 := by simp [e]
  simpa only [mul_one,mul_zero,h0] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => e (x*t))
      (f' := fun t => e (x*t) * c) (fun y _ => (hder y).hasDerivWithinAt) hnorm

theorem diff_grid (D X : ℕ) (A : Finset ℕ) (hd : X < D) (ha : ∀ a ∈ A, a ≤ X) :
    (∑ i ∈ Finset.range D, ‖wave A (((i : ℝ)+1) / D) - wave A ((i : ℝ) / D)‖^2)
      ≤ (D : ℝ)*A.card*(8*(X : ℝ)/D)^2 := by
  let c : ℕ → ℂ := fun a => e ((a : ℝ)/D) - 1
  have h (i : ℕ) : wave A (((i : ℝ)+1) / D) - wave A ((i : ℝ) / D) =
      ∑ a ∈ A, c a * e ((a : ℝ) * ((i : ℝ)/D)) := by
    rw [wave, wave, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [c,add_div,mul_add,mul_one_div,e_add]
    ring
  simp only [h]
  rw [parseval_weighted D X A hd ha c, mul_assoc (D : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha' => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (e_lipschitz_zero (x := (a:ℝ)/D) (by positivity)).trans
  rw [← mul_div_assoc]
  gcongr
  exact ha a ha'

end Erdos432.Large

end

/-! ## Diff -/

section

/-! Discrete sampling estimate on disjoint intervals. -/
namespace Erdos432.Large

open Finset

private theorem step_bound (g : ℕ → ℂ) (a R j : ℕ) (hj : j < R) :
    ‖g a‖^2 ≤ 2*‖g (a+j)‖^2 + 2*(R : ℝ)*
      (∑ t ∈ range R, ‖g (a+t+1) - g (a+t)‖^2) := by
  let d : ℕ → ℂ := fun t => g (a+t+1) - g (a+t)
  have ht : ∑ t ∈ range j, d t = g (a+j) - g a := by
    simpa only [d,Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun t => g (a+t)) j
  have hs : ‖g (a+j) - g a‖ ≤ ∑ t ∈ range R, ‖d t‖ := by
    rw [← ht]
    exact (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hj.le) fun _ _ _ => norm_nonneg _)
  have hc : (∑ t ∈ range R, ‖d t‖)^2 ≤
      (R : ℝ) * ∑ t ∈ range R, ‖d t‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range R) (fun _ => (1 : ℝ)) (fun t => ‖d t‖)
  have hh : ‖g a‖ ≤ ‖g (a+j)‖ + ∑ t ∈ range R, ‖d t‖ := by
    have hd := norm_sub_le (g (a+j)) (g (a+j) - g a)
    rw [sub_sub_cancel] at hd
    exact hd.trans (add_le_add le_rfl hs)
  have hh' := pow_le_pow_left₀ (norm_nonneg _) hh 2
  change ‖g a‖^2 ≤ 2*‖g (a+j)‖^2 + 2*(R : ℝ)*(∑ t ∈ range R, ‖d t‖^2)
  linarith only [hh', hc, sq_nonneg (‖g (a+j)‖ - ∑ t ∈ range R, ‖d t‖)]

private theorem one_window (g : ℕ → ℂ) (a R : ℕ) :
    (R : ℝ)*‖g a‖^2 ≤ 2*(∑ j ∈ range R, ‖g (a+j)‖^2) +
      2*(R : ℝ)^2 * (∑ t ∈ range R, ‖g (a+t+1) - g (a+t)‖^2) := by
  have hs := sum_le_sum (s := range R) (fun j hj => step_bound g a R j (mem_range.mp hj))
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  linarith only [hs]

private theorem pack_windows {ι : Type} (I : Finset ι) (f : ι → ℕ)
    (D R : ℕ) (hb : ∀ i ∈ I, f i + R ≤ 2*D)
    (hin : Set.InjOn (fun z : ι × ℕ => f z.1 + z.2)
      (↑(I.product (range R)) : Set (ι × ℕ)))
    (F : ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ i ∈ I, ∑ j ∈ range R, F (f i+j)) ≤ ∑ u ∈ range (2*D), F u := by
  let G (z : ι × ℕ) := f z.1 + z.2
  have hsub : (I.product (range R)).image G ⊆ range (2*D) := by
    intro x hx
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp h
    exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp hj) (f i)).trans_le (hb i hi))
  have he := sum_le_sum_of_subset_of_nonneg (f := F) hsub (fun x _ _ => hF x)
  rw [sum_image hin] at he
  exact (sum_product I (range R) (fun z => F (G z))).symm.le.trans he

theorem windows {ι : Type} (I : Finset ι) (f : ι → ℕ) (g : ℕ → ℂ) (D R : ℕ)
    (hb : ∀ i ∈ I, f i + R ≤ 2*D)
    (hin : Set.InjOn (fun z : ι × ℕ => f z.1 + z.2)
      (↑(I.product (Finset.range R)) : Set (ι × ℕ))) :
    (R : ℝ) * (∑ i ∈ I, ‖g (f i)‖^2) ≤
      2 * (∑ u ∈ Finset.range (2*D), ‖g u‖^2) +
      2 * (R : ℝ)^2 * (∑ u ∈ Finset.range (2*D), ‖g (u+1) - g u‖^2) := by
  have hs := sum_le_sum (s := I) (fun i _ => one_window g (f i) R)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  exact hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pack_windows I f D R hb hin
      (fun u => ‖g u‖^2) (fun _ => sq_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left (pack_windows I f D R hb hin
      (fun u => ‖g (u+1)-g u‖^2) (fun _ => sq_nonneg _)) (by positivity)))

end Erdos432.Large

end

/-! ## Space -/

section

namespace Erdos432.Large
open Finset

def freq (T : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((range (T+1)) ×ˢ (range (T+1))) ×ˢ ((range (T+1)) ×ˢ (range (T+1)))).filter
    fun z => z.1.1.Prime ∧ z.1.2.Prime ∧ z.1.1 < z.1.2 ∧ 0 < z.2.1 ∧ z.2.1 < z.1.1 ∧
      0 < z.2.2 ∧ z.2.2 < z.1.2

theorem mem_freq {T p q h k : ℕ} :
    ((p,q),(h,k)) ∈ freq T ↔
      p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ T ∧ 0 < h ∧ h < p ∧ 0 < k ∧ k < q := by
  simp only [freq, mem_filter, Finset.mem_product,mem_range]
  constructor
  · rintro ⟨⟨⟨_,hle⟩,_⟩,hp,hq,hpq,hs⟩
    exact ⟨hp,hq,hpq,by omega,hs⟩
  · rintro ⟨hp,hq,hpq,hle,h1,h2,h3,h4⟩
    exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,hp,hq,hpq,h1,h2,h3,h4⟩

noncomputable def point (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  (z.2.1 : ℝ)/z.1.1 + (z.2.2 : ℝ)/z.1.2

private abbrev Label := (ℕ × ℕ) × (ℕ × ℕ)
private def nm (z : Label) := z.2.1*z.1.2 + z.2.2*z.1.1
private def dn (z : Label) := z.1.1*z.1.2

private theorem reduced {T : ℕ} {z : Label} (hz : z ∈ freq T) :
    (dn z).Coprime (nm z) := by
  rcases z with ⟨⟨p,q⟩,h,k⟩
  obtain ⟨hp,hq,hpq,_,hh,hhp,hk,hkq⟩ := mem_freq.mp hz
  change (p*q).Coprime (h*q + k*p)
  have h₁ : p.Coprime (h*q + k*p) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp ((Nat.dvd_add_iff_left (Nat.dvd_mul_left p k)).mpr hd) with d|d
    · exact (not_le_of_gt hhp) (Nat.le_of_dvd hh d)
    · exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
  have h₂ : q.Coprime (h*q + k*p) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    rcases hq.dvd_mul.mp ((Nat.dvd_add_iff_right (Nat.dvd_mul_left q h)).mpr hd) with d|d
    · exact (not_le_of_gt hkq) (Nat.le_of_dvd hk d)
    · exact (not_le_of_gt hpq) (Nat.le_of_dvd hp.pos d)
  exact (h₁.symm.mul_right h₂.symm).symm

private theorem den_bounds {T : ℕ} {z : Label} (hz : z ∈ freq T) :
    0 < dn z ∧ dn z ≤ T^2 ∧ nm z < 2*dn z ∧ dn z ∣ T.factorial^2 := by
  rcases z with ⟨⟨p,q⟩,h,k⟩
  obtain ⟨hp,hq,hpq,hqT,_,hh,_,hk⟩ := mem_freq.mp hz
  have hpT := hpq.le.trans hqT
  change 0 < p*q ∧ p*q ≤ T^2 ∧ h*q+k*p < 2*(p*q) ∧ p*q ∣ T.factorial^2
  rw [sq, sq]
  refine ⟨Nat.mul_pos hp.pos hq.pos, Nat.mul_le_mul hpT hqT, ?_,
    Nat.mul_dvd_mul (Nat.dvd_factorial hp.pos hpT) (Nat.dvd_factorial hq.pos hqT)⟩
  have ht := Nat.mul_lt_mul_of_pos_right hk hp.pos
  rw [Nat.mul_comm q p] at ht
  have := Nat.mul_lt_mul_of_pos_right hh hq.pos
  omega

private theorem label_ext {T : ℕ} {z z' : Label} (hz : z ∈ freq T) (hz' : z' ∈ freq T)
    (he : nm z * dn z' = nm z' * dn z) : z = z' := by
  have hd : dn z = dn z' := by
    apply Nat.dvd_antisymm
    · exact (reduced hz).dvd_of_dvd_mul_left (he.symm ▸ Nat.dvd_mul_left _ _)
    · exact (reduced hz').dvd_of_dvd_mul_left (he ▸ Nat.dvd_mul_left _ _)
  rw [hd] at he
  have hm := Nat.mul_right_cancel (den_bounds hz').1 he
  rcases z with ⟨⟨p,q⟩,h,k⟩
  rcases z' with ⟨⟨a,b⟩,c,d⟩
  obtain ⟨hp,hq,hpq,_,_,hh,_,_⟩ := mem_freq.mp hz
  obtain ⟨ha,hb,hab,_,_,hc,_,_⟩ := mem_freq.mp hz'
  change p*q = a*b at hd
  change h*q+k*p = c*b+d*a at hm
  have ep : p = a := by
    have hpa : p ∣ a*b := hd ▸ Nat.dvd_mul_right _ _
    rcases hp.dvd_mul.mp hpa with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp ha).mp h
    · have epb := (Nat.prime_dvd_prime_iff_eq hp hb).mp h
      have he' : q = a := Nat.mul_right_cancel hb.pos (by rw [← hd, Nat.mul_comm p q, epb])
      omega
  subst a
  have eq := Nat.mul_left_cancel hp.pos hd
  subst b
  have hn : ∀ u v i j : ℕ, u < v → v < p → u*q+i*p = v*q+j*p → False := by
    intro u v i j huv hv e
    have hvq : p ∣ (v-u)*q := by
      rw [Nat.mul_sub_right_distrib]
      have : p ∣ (v*q+j*p)-(u*q+j*p) := by
        rw [← e,Nat.add_sub_add_left]
        exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
      rwa [Nat.add_sub_add_right] at this
    have he' := ((Nat.coprime_primes hp hq).mpr hpq.ne).dvd_of_dvd_mul_right hvq
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) he'
    omega
  have eh : h = c := by
    rcases lt_trichotomy h c with h|h|h
    · exact (hn _ _ _ _ h hc hm).elim
    · exact h
    · exact (hn _ _ _ _ h hh hm.symm).elim
  subst c
  have ek := Nat.mul_right_cancel hp.pos (Nat.add_left_cancel hm)
  subst d
  rfl

/-- Distinct fractions with denominators of product at most X are separated
by at least D/X units in the common integer coordinates. -/
private theorem cross_le {T X D R : ℕ} (ht : T^4 ≤ X) (hD : D = 2*X*R)
    (f : Label → ℕ) (hf : ∀ z ∈ freq T, f z * dn z = nm z * D)
    {z z' : Label} (hz : z ∈ freq T) (hz' : z' ∈ freq T)
    (h : f z < f z' + R) : nm z * dn z' ≤ nm z' * dn z := by
  have h₁ := den_bounds hz
  have h₂ := den_bounds hz'
  have hd : dn z * dn z' ≤ X := by
    exact (Nat.mul_le_mul h₁.2.1 h₂.2.1).trans ((show T^2*T^2 = T^4 by ring).le.trans ht)
  have hr : R * (dn z * dn z') ≤ D := by
    rw [hD,Nat.mul_comm R]
    exact Nat.mul_le_mul_right _ (by omega)
  by_contra! hn
  have hlt : (nm z * dn z')*D < (nm z' * dn z)*D + D := by
    calc
      _ = f z*(dn z*dn z') := by rw [← Nat.mul_assoc, hf z hz]; ring
      _ < (f z'+R)*(dn z*dn z') := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos h₁.1 h₂.1)
      _ = (nm z'*dn z)*D + R*(dn z*dn z') := by
        rw [Nat.add_mul, Nat.mul_comm (dn z), ← Nat.mul_assoc, hf z' hz']
        ring
      _ ≤ _ := Nat.add_le_add_left hr _
  have hge := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hn)
  rw [Nat.succ_mul] at hge
  exact (not_le_of_gt hlt) hge

theorem spacing (T X : ℕ) (hx : 0 < X) (ht : T^4 ≤ X) :
    ∃ (D R : ℕ) (f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ),
      X < D ∧ 0 < R ∧ D = 2*X*R ∧
      (∀ z ∈ freq T, (f z : ℝ)/D = point z ∧ f z + R ≤ 2*D) ∧
      Set.InjOn (fun zr => f zr.1 + zr.2)
        (↑((freq T).product (range R)) : Set (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) := by
  let R := T.factorial^2
  let D := 2*X*R
  let f := fun z : Label => nm z * (D / dn z)
  have hR : 0 < R := Nat.pow_pos (Nat.factorial_pos _)
  have hD : 0 < D := Nat.mul_pos (by positivity) hR
  have hf : ∀ z ∈ freq T, f z * dn z = nm z * D := by
    intro z hz
    have hd : dn z ∣ D := (den_bounds hz).2.2.2.trans (Nat.dvd_mul_left R _)
    exact (Nat.mul_assoc _ _ _).trans (congrArg (nm z * ·) (Nat.div_mul_cancel hd))
  refine ⟨D,R,f,lt_of_lt_of_le (show X < 2*X by omega) (Nat.le_mul_of_pos_right _ hR),
    hR,rfl,?_,?_⟩
  · intro z hz
    constructor
    · have hf' : (f z : ℝ) * dn z = (nm z : ℝ) * D := by exact_mod_cast hf z hz
      rcases z with ⟨⟨p,q⟩,h,k⟩
      obtain ⟨hp,hq,_⟩ := mem_freq.mp hz
      have hp' := hp.pos
      have hq' := hq.pos
      change (f ((p,q),(h,k)) : ℝ) / D = (h : ℝ) / p + (k : ℝ) / q
      simp only [dn,nm,Nat.cast_mul,Nat.cast_add] at hf'
      field_simp
      linarith only [hf']
    · obtain ⟨hd,hdT,hn,_⟩ := den_bounds hz
      have hd' : dn z ≤ 2*X := by
        have htt : T^2 ≤ T^4 := by
          have hpos : 0 < T := Nat.pos_of_ne_zero fun he => by simp [he] at hdT; omega
          exact Nat.pow_le_pow_right hpos (by decide)
        omega
      have hR' : R * dn z ≤ D := by
        rw [Nat.mul_comm R]
        exact Nat.mul_le_mul_right _ hd'
      apply Nat.le_of_mul_le_mul_right _ hd
      rw [Nat.add_mul,hf z hz]
      exact (Nat.add_le_add_left hR' _).trans
        (by rw [← Nat.succ_mul, show 2*D*dn z = 2*dn z*D by ring]
            exact Nat.mul_le_mul_right D (Nat.succ_le_of_lt hn))
  · rintro ⟨z,s⟩ hs ⟨z',s'⟩ hs' he
    obtain ⟨hz,hs⟩ := mem_product.mp hs
    obtain ⟨hz',hs'⟩ := mem_product.mp hs'
    change f z + s = f z' + s' at he
    change z ∈ freq T at hz
    change z' ∈ freq T at hz'
    have hs₁ : s < R := mem_range.mp hs
    have hs₂ : s' < R := mem_range.mp hs'
    have h₁ := cross_le ht (D:=D) (R:=R) rfl f hf hz hz' (by omega)
    have h₂ := cross_le ht (D:=D) (R:=R) rfl f hf hz' hz (by omega)
    have ez := label_ext hz hz' (le_antisymm h₁ h₂)
    subst z'
    rw [Nat.add_left_cancel he]

end Erdos432.Large

end

/-! ## Grid -/

section

/-! Sampling the exponential transform on a sufficiently fine grid. -/
namespace Erdos432.Large
open Finset

private theorem grid_period (g : ℕ → ℝ) (D : ℕ)
    (hp : ∀ i, g (i+D) = g i) :
    (∑ i ∈ range (2*D), g i) = 2 * ∑ i ∈ range D, g i := by
  rw [two_mul, sum_range_add, two_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm]
  exact hp i

private theorem grid_wave_period (A : Finset ℕ) (D : ℕ) (hd : 0 < D) (u : ℕ) :
    wave A (((u+D : ℕ) : ℝ) / D) = wave A ((u : ℝ) / D) := by
  have hd' : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [Nat.cast_add, add_div, div_self hd']
  exact sum_congr rfl (fun a _ => e_mul_nat_add a ((u : ℝ) / D))

private theorem grid_sample {ι : Type} (I : Finset ι) (f : ι → ℕ)
    (X D R : ℕ) (A : Finset ℕ) (hd : X < D) (ha : ∀ a ∈ A, a ≤ X)
    (hb : ∀ i ∈ I, f i + R ≤ 2*D)
    (hin : Set.InjOn (fun z : ι × ℕ => f z.1 + z.2)
      (↑(I.product (range R)) : Set (ι × ℕ))) :
    (R : ℝ) * (∑ i ∈ I, ‖wave A ((f i : ℝ) / D)‖^2) ≤
    4 * ((D : ℝ) * A.card) + 4 * (R : ℝ)^2 * ((D : ℝ)*A.card*(8*(X : ℝ)/D)^2) := by
  let g (u : ℕ) := wave A ((u : ℝ) / D)
  have hp : ∀ u, g (u+D) = g u := grid_wave_period A D (by omega)
  have hs := windows I f g D R hb hin
  have h0 : (∑ u ∈ range (2*D), ‖g u‖^2) = 2 * ((D : ℝ) * A.card) :=
    (grid_period (fun u => ‖g u‖^2) D (by intro u; dsimp only; rw [hp])).trans
      (congrArg (2 * ·) (parseval_grid D X A hd ha))
  have h1 : (∑ u ∈ range (2*D), ‖g (u+1)-g u‖^2) ≤
      2 * ((D : ℝ)*A.card*(8*(X : ℝ)/D)^2) := by
    rw [grid_period (fun u => ‖g (u+1)-g u‖^2) D (by
      intro u
      dsimp only
      rw [show u+D+1 = u+1+D by omega, hp,hp])]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [g, Nat.cast_add, Nat.cast_one] using diff_grid D X A hd ha
  rw [h0] at hs
  refine hs.trans ?_
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1
    (show (0 : ℝ) ≤ 2 * (R : ℝ)^2 by positivity)))
  exact le_of_eq (by ring)

/-- Large sieve for the grid of frequencies with two prime denominators. -/
theorem grid_upper (T X : ℕ) (hx : 0 < X) (ht : T^4 ≤ X) (A : Finset ℕ)
    (ha : ∀ a ∈ A, a ≤ X) :
    (∑ z ∈ freq T, ‖wave A (point z)‖^2) ≤ 1000 * (X : ℝ) * A.card := by
  obtain ⟨D,R,f,hd,hr,hD,hf,hin⟩ := spacing T X hx ht
  have hs := grid_sample (freq T) f X D R A hd ha (fun i hi => (hf i hi).2) hin
  have he : (∑ i ∈ freq T, ‖wave A ((f i : ℝ) / D)‖^2) =
      ∑ i ∈ freq T, ‖wave A (point i)‖^2 :=
    sum_congr rfl (fun i hi => by rw [(hf i hi).1])
  rw [he,hD] at hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr)
  refine hs.trans ?_
  push_cast
  calc
    _ = (R : ℝ) * (136 * (X : ℝ) * A.card) := by
      field_simp
      ring
    _ ≤ _ := by gcongr; norm_num

end Erdos432.Large

end

/-! ## Pair -/

section

/-!
The lower bound for a pair of prime denominators. We retain every
nonzero mode, including when a residue is shared. Leakage is bounded
after summation over the large side.
-/
namespace Erdos432.Large
open Finset
open scoped Pointwise

def modes (p : ℕ) := (range p).erase 0
noncomputable def loss (B : Finset ℕ) (p x : ℕ) : ℝ :=
  ∑ y ∈ B, if p ∣ x + y then (p : ℝ) else 0

theorem loss_nonneg (B : Finset ℕ) (p x : ℕ) : 0 ≤ loss B p x := by
  unfold loss
  apply sum_nonneg
  intro y _
  split <;> positivity

theorem loss_control {A B : Finset ℕ}
    (h : ((A : Set ℕ) + (B : Set ℕ)).Pairwise Nat.Coprime) (p : ℕ) (hp : p.Prime) :
    ∑ x ∈ A, loss B p x ≤ (B.card : ℝ) * p := by
  unfold loss
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  have hh : (A.filter fun x => p ∣ x+y).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    by_contra hn
    have hv := Nat.dvd_gcd hd he
    have hv' : x+y ≠ z+y := fun h => hn (Nat.add_right_cancel h)
    rw [(h (Set.add_mem_add hx hy) (Set.add_mem_add hz hy) hv').gcd_eq_one] at hv
    exact hp.ne_one (Nat.eq_one_of_dvd_one hv)
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hh)

theorem one_mode (B : Finset ℕ) (p x : ℕ) (hp : p.Prime) :
    (∑ h ∈ modes p, e ((x : ℝ) * (h / (p : ℝ))) * wave B (h / (p : ℝ))) =
      ((loss B p x - B.card : ℝ) : ℂ) := by
  unfold wave loss modes
  simp only [mul_sum]
  rw [sum_comm]
  have h₀ : e 0 = 1 := by simpa using e_nat 0
  calc
    _ = ∑ y ∈ B, ((if p ∣ x+y then (p : ℂ) else 0) - 1) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [← e_add, ← add_mul, ← Nat.cast_add]
      rw [sum_erase_eq_sub (mem_range.mpr hp.pos), char_sum _ _ hp.pos]
      simp [h₀]
    _ = _ := by
      rw [sum_sub_distrib, sum_const, Complex.ofReal_sub, Complex.ofReal_sum]
      simp [apply_ite]

theorem mode_identity (A B : Finset ℕ) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ h ∈ modes p, ∑ k ∈ modes q,
      wave A (h / (p : ℝ) + k / (q : ℝ)) *
       (wave B (h / (p : ℝ)) * wave B (k / (q : ℝ)))) =
    ((∑ x ∈ A, (loss B p x - B.card) * (loss B q x - B.card) : ℝ) : ℂ) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul,
    ← one_mode B p _ hp, ← one_mode B q _ hq, sum_mul_sum]
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs => arg 1; unfold wave
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_add,e_add]
  ring

theorem pair_lower {A B : Finset ℕ}
    (h : ((A : Set ℕ) + (B : Set ℕ)).Pairwise Nat.Coprime)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : 2*(p+q) ≤ A.card) :
    (A.card : ℝ) * B.card^2 / 2 ≤
    ∑ h ∈ modes p, ∑ k ∈ modes q,
      ‖wave A (h / (p : ℝ) + k / (q : ℝ))‖ *
       ‖wave B (h / (p : ℝ)) * wave B (k / (q : ℝ))‖ := by
  have hlo : (A.card : ℝ) * B.card^2 / 2 ≤
      ∑ x ∈ A, (loss B p x - B.card) * (loss B q x - B.card) := by
    calc
      _ ≤ ∑ x ∈ A, ((B.card : ℝ)^2 - B.card*loss B p x - B.card*loss B q x) := by
        rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
        have hh : 2*((p : ℝ)+q) ≤ A.card := by exact_mod_cast ha
        linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (B.card:ℝ)),
          mul_le_mul_of_nonneg_left (loss_control h p hp) (Nat.cast_nonneg (α := ℝ) B.card),
          mul_le_mul_of_nonneg_left (loss_control h q hq) (Nat.cast_nonneg (α := ℝ) B.card)]
      _ ≤ _ := by
        refine sum_le_sum fun x _ => ?_
        linarith only [mul_nonneg (loss_nonneg B p x) (loss_nonneg B q x)]
  refine hlo.trans ?_
  rw [← Complex.norm_of_nonneg (le_trans (by positivity) hlo), ← mode_identity A B p q hp hq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
  simp only [norm_mul, le_refl]

end Erdos432.Large

end

/-! ## Count -/

section

namespace Erdos432.Large
open Finset Erdos432.Popular
open scoped Pointwise

def pairs (T : ℕ) :=
  ((primesTo T) ×ˢ (primesTo T)).filter fun w => w.1 < w.2

theorem mem_pairs {T p q : ℕ} :
    (p,q) ∈ pairs T ↔ p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ T := by
  simp only [pairs,mem_filter,mem_product,mem_primesTo]
  exact ⟨fun h => ⟨h.1.1.2,h.1.2.2,h.2,h.1.2.1⟩,fun h =>
    ⟨⟨⟨h.2.2.1.le.trans h.2.2.2,h.1⟩, h.2.2.2,h.2.1⟩,h.2.2.1⟩⟩

theorem pairs_count (T : ℕ) :
    (primesTo T).card ^ 2 ≤ 2 * (pairs T).card + (primesTo T).card := by
  let P := primesTo T
  let S := pairs T
  let D := P.image (fun p => (p,p))
  have hsub : P ×ˢ P ⊆ (S ∪ S.image Prod.swap) ∪ D := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    rcases lt_trichotomy p q with hlt|rfl|hgt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hlt⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(q,p),mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,hgt⟩,rfl⟩))
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      (show D.card ≤ P.card from card_image_le)))
  rw [card_product] at hle
  rwa [sq, two_mul]

theorem pairs_lower (T L : ℕ) (ht : 3 ≤ T) (hl : T ≤ 2^L) :
    T^2 ≤ 16*L^2*(pairs T).card := by
  have hp : 2 ≤ (primesTo T).card := by
    have hs : ({2,3} : Finset ℕ) ⊆ primesTo T := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_primesTo.mpr ⟨by omega,Nat.prime_two⟩,mem_primesTo.mpr ⟨ht,Nat.prime_three⟩⟩
    exact le_trans (by decide) (card_le_card hs)
  have h1 := prime_power_lower (T-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at h1
  have h2 := h1.trans (Nat.pow_le_pow_left hl _)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h2
  have h3 : T ≤ 2*L*(primesTo T).card := by rw [mul_assoc]; omega
  have h4 : (primesTo T).card^2 ≤ 4*(pairs T).card := by
    nlinarith [pairs_count T]
  calc
    _ ≤ (2*L*(primesTo T).card)^2 := Nat.pow_le_pow_left h3 _
    _ = (2*L)^2 * (primesTo T).card^2 := mul_pow _ _ _
    _ ≤ (2*L)^2 * (4*(pairs T).card) := Nat.mul_le_mul_left _ h4
    _ = _ := by ring

theorem sum_modes (T : ℕ) (F : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) :
    ∑ z ∈ freq T, F z =
      ∑ pq ∈ pairs T, ∑ h ∈ modes pq.1, ∑ k ∈ modes pq.2, F (pq,(h,k)) := by
  let S (v : ℕ × ℕ) := (modes v.1) ×ˢ (modes v.2)
  calc
    _ = ∑ z ∈ (pairs T).sigma S, F (z.1,z.2) := by
      refine sum_bij (fun z _ => ⟨z.1,z.2⟩) ?_ ?_ ?_ (by intros; rfl)
      · rintro ⟨⟨p,q⟩,⟨h,k⟩⟩ hz
        simp only [mem_freq] at hz
        simp only [mem_sigma, S, mem_pairs, mem_product, modes, mem_erase, mem_range]
        exact ⟨⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1⟩,by omega⟩
      · rintro ⟨z,u⟩ _ ⟨v,w⟩ _ e
        simpa using e
      · rintro ⟨⟨p,q⟩,⟨h,k⟩⟩ hz
        simp only [mem_sigma,S,mem_pairs,mem_product,modes,mem_erase,mem_range] at hz
        exact ⟨((p,q),(h,k)),mem_freq.mpr ⟨hz.1.1,hz.1.2.1,hz.1.2.2.1,hz.1.2.2.2,by omega⟩,rfl⟩
    _ = _ := by rw [sum_sigma]; simp only [S,sum_product]

noncomputable def amp (B : Finset ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  ‖wave B (z.2.1 / (z.1.1 : ℝ)) * wave B (z.2.2 / (z.1.2 : ℝ))‖

theorem signal {A B : Finset ℕ}
    (h : ((A : Set ℕ) + (B : Set ℕ)).Pairwise Nat.Coprime)
    (T : ℕ) (ha : 4*T ≤ A.card) :
    ((pairs T).card : ℝ)*((A.card : ℝ)*B.card^2/2) ≤
      ∑ z ∈ freq T, ‖wave A (point z)‖ * amp B z := by
  rw [sum_modes, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  rintro ⟨p,q⟩ hz
  obtain ⟨hp,hq,hlt,hle⟩ := mem_pairs.mp hz
  exact pair_lower h p q hp hq (by omega)

theorem signal_sq {A B : Finset ℕ}
    (h : ((A : Set ℕ) + (B : Set ℕ)).Pairwise Nat.Coprime)
    (T : ℕ) (ha : 4*T ≤ A.card) :
    (((pairs T).card : ℝ)*((A.card : ℝ)*B.card^2/2))^2 ≤
      (∑ z ∈ freq T, ‖wave A (point z)‖^2) * ∑ z ∈ freq T, amp B z ^ 2 :=
  (pow_le_pow_left₀ (by positivity) (signal h T ha) 2).trans
    (sum_mul_sq_le_sq_mul_sq (freq T) _ _)

end Erdos432.Large

end

/-! ## Weight -/

section

/-!
The second moment of the nonconstant modes. Off the diagonal, primes
giving a collision divide a fixed positive difference. The proof does
not use an asymptotic estimate of the distribution of primes.
-/
namespace Erdos432.Large
open Finset Erdos432.Popular

noncomputable def budget (B : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ h ∈ modes p, ‖wave B (h / (p : ℝ))‖^2

theorem budget_pos (B : Finset ℕ) (p : ℕ) : 0 ≤ budget B p :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem complete_modes (B : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    (∑ h ∈ range p, ‖wave B (h / (p : ℝ))‖^2) =
      ∑ a ∈ B, ∑ b ∈ B, if a ≡ b [MOD p] then (p : ℝ) else 0 := by
  apply Complex.ofReal_injective
  simp only [wave,Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [char_pair p a b hp]
  split <;> simp

private theorem diff_card {T L a b : ℕ} (ha : a ≤ 2^L) (hb : b ≤ 2^L) (hne : a ≠ b) :
    ((primesTo T).filter fun p => a ≡ b [MOD p]).card ≤ L := by
  let d := max a b - min a b
  have hd : 0 < d := by unfold d; omega
  have hle : d ≤ 2^L := by unfold d; omega
  let S := (primesTo T).filter fun p => a ≡ b [MOD p]
  have hs : S ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨(mem_primesTo.mp hp).2, ?_, hd.ne'⟩
    rcases le_total a b with h|h
    · rw [show d = b - a by unfold d; omega]
      exact (Nat.modEq_iff_dvd' h).mp e
    · rw [show d = a - b by unfold d; omega]
      exact (Nat.modEq_iff_dvd' h).mp e.symm
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  calc
    _ = ∏ _ ∈ S, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      exact (mem_primesTo.mp (mem_filter.mp hp).1).2.two_le
    _ ≤ d := Nat.le_of_dvd hd ((prod_dvd_prod_of_subset _ _ (fun n => n) hs).trans
        (Nat.prod_primeFactors_dvd d))
    _ ≤ _ := hle

private theorem same_mode_sum {T L a b : ℕ} (ha : a ≤ 2^L) (hb : b ≤ 2^L) :
    (∑ p ∈ primesTo T, if a ≡ b [MOD p] then (p : ℝ) else 0)
      ≤ (if a = b then (T : ℝ)^2 else 0) + T * (L : ℝ) := by
  let S := (primesTo T).filter fun p => a ≡ b [MOD p]
  have ht : S.card ≤ T := by
    have hs : S ⊆ Icc 1 T := by
      intro p hp
      obtain ⟨h,hp'⟩ := mem_primesTo.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨hp'.pos,h⟩
    simpa using card_le_card hs
  rw [← sum_filter]
  have hw : (∑ p ∈ S, (p : ℝ)) ≤ ∑ _ ∈ S, (T : ℝ) :=
    sum_le_sum fun p hp => by exact_mod_cast (mem_primesTo.mp (mem_filter.mp hp).1).1
  rw [sum_const,nsmul_eq_mul] at hw
  refine hw.trans ?_
  split_ifs with he
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (S.card : ℝ) ≤ T)
      (Nat.cast_nonneg (α:=ℝ) T)).trans (by rw [sq]; exact le_add_of_nonneg_right (by positivity))
  · rw [zero_add,mul_comm (T : ℝ)]
    have hc : S.card ≤ L := diff_card ha hb he
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem total_budget (B : Finset ℕ) (T L : ℕ) (hB : ∀ b ∈ B, b ≤ 2^L)
    (ht : T ≤ B.card) (hb : 0 < B.card) (hl : 1 ≤ L) :
    (∑ p ∈ primesTo T, budget B p) ≤ 3 * (T : ℝ) * B.card^2 * L := by
  calc
    _ ≤ ∑ p ∈ primesTo T, ∑ a ∈ B, ∑ b ∈ B,
        if a ≡ b [MOD p] then (p : ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      rw [← complete_modes B p (mem_primesTo.mp hp).2.pos]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset 0 (range p))
        (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ a ∈ B, ∑ b ∈ B, ((if a = b then (T : ℝ)^2 else 0) + T * (L : ℝ)) := by
      rw [sum_comm]
      refine sum_le_sum fun a ha => ?_
      rw [sum_comm]
      exact sum_le_sum fun b hb' => same_mode_sum (hB a ha) (hB b hb')
    _ = (B.card : ℝ)*((T : ℝ)^2 + (B.card : ℝ)*(T*(L : ℝ))) := by
      rw [← nsmul_eq_mul B.card (_ + _), ← sum_const]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_add_distrib,sum_ite_eq,if_pos ha,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have ht' : (T : ℝ) ≤ B.card := by exact_mod_cast ht
      have hb' : (0 : ℝ) < B.card := by exact_mod_cast hb
      have hl' : (1 : ℝ) ≤ L := by exact_mod_cast hl
      calc
        _ ≤ (B.card : ℝ)*((T : ℝ)*B.card + (B.card : ℝ)*(T*(L : ℝ))) := by
          rw [sq]
          gcongr
        _ ≤ _ := by
          have hh : (1 : ℝ) ≤ 2*L := by linarith
          linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (T : ℝ)*B.card^2 by positivity)]

end Erdos432.Large

end

/-! ## Finish -/

section

namespace Erdos432.Large

theorem finish (m b t l x w : ℕ) (hm : 0 < m) (hb : 0 < b) (ht : 0 < t) (hl : 0 < l)
    (hw : t^2 ≤ 16*l^2*w)
    (h : ((w:ℝ)*((m:ℝ)*b^2/2))^2 ≤ (1000*(x:ℝ)*m) * (3*(t:ℝ)*b^2*l)^2) :
    m*t^2 ≤ 10000000*x*l^6 := by
  have hw' : (t:ℝ)^2 ≤ 16*(l:ℝ)^2*w := by exact_mod_cast hw
  have hs : (m:ℝ)*t^2 ≤ 9216000*(x:ℝ)*l^6 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)*t^2*b^4 by positivity)
    calc
      _ = ((t:ℝ)^2*(m*b^2))^2 := by ring
      _ ≤ ((16*(l:ℝ)^2*w)*(m*b^2))^2 := by gcongr
      _ = (32*(l:ℝ)^2)^2*((w:ℝ)*((m:ℝ)*b^2/2))^2 := by ring
      _ ≤ (32*(l:ℝ)^2)^2*((1000*(x:ℝ)*m) * (3*(t:ℝ)*b^2*l)^2) := by gcongr
      _ = _ := by ring
  have hnat : m*t^2 ≤ 9216000*x*l^6 := by exact_mod_cast hs
  exact hnat.trans (by gcongr; decide)

end Erdos432.Large

end

/-! ## Sieve -/

section

namespace Erdos432.Large
open Finset Erdos432.Popular
open scoped Pointwise

theorem amp_upper (B : Finset ℕ) (T L : ℕ) (hB : ∀ b ∈ B, b ≤ 2^L)
    (ht : T ≤ B.card) (hb : 0 < B.card) (hl : 1 ≤ L) :
    (∑ z ∈ freq T, amp B z^2) ≤ (3*(T : ℝ)*B.card^2*L)^2 := by
  rw [sum_modes]
  calc
    _ = ∑ v ∈ pairs T, budget B v.1 * budget B v.2 := by
      simp only [budget, amp, sum_mul_sum, norm_mul, mul_pow]
    _ ≤ ∑ v ∈ (primesTo T) ×ˢ (primesTo T), budget B v.1 * budget B v.2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => mul_nonneg (budget_pos _ _) (budget_pos _ _))
    _ = (∑ p ∈ primesTo T, budget B p)^2 := by rw [sum_product,sq,sum_mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => budget_pos _ _)
      (total_budget B T L hB ht hb hl) _

/-- Two prime denominators yield a bound even when the sets share
residues after reflection. Both summands may depend on X. -/
theorem sieve (A B : Finset ℕ) (X L T : ℕ) (hl : 1 ≤ L) (hu : X ≤ 2^L)
    (hA : ∀ a ∈ A, a ≤ X) (hB : ∀ b ∈ B, b ≤ X)
    (h : ((A : Set ℕ) + (B : Set ℕ)).Pairwise Nat.Coprime)
    (ht : 3 ≤ T) (htb : T ≤ B.card) (htx : T^4 ≤ X) (hta : 4*T ≤ A.card) :
    A.card*T^2 ≤ 10000000*X*L^6 := by
  have ht' : 0 < T := by omega
  have ht1 : T ≤ X := (show T ≤ T^4 by simpa using Nat.pow_le_pow_right ht' (show 1 ≤ 4 by decide)).trans htx
  have hpow := pairs_lower T L ht (ht1.trans hu)
  refine finish _ _ _ _ _ _ (by omega) (by omega) ht' hl hpow ((signal_sq h T hta).trans ?_)
  exact mul_le_mul (grid_upper T X (by omega) htx A hA)
    (amp_upper B T L (fun b hb => (hB b hb).trans hu) htb (by omega) hl)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end Erdos432.Large

end

/-! ## Cases -/

section

/-! Optimize the large-sieve parameter by truncating the smaller cardinality
at the integer fourth root of the length. -/

namespace Erdos432.Large

private theorem fourth_root {n X : ℕ} :
    n ≤ X.sqrt.sqrt ↔ n^4 ≤ X := by
  rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]

theorem dichotomy (m b X L : ℕ) (hb : 3 ≤ b) (_hbm : b ≤ m) (hx : 81 ≤ X) (hl : 1 ≤ L)
    (ls : ∀ T : ℕ, 3 ≤ T → T ≤ b → T^4 ≤ X → 4*T ≤ m → m*T^2 ≤ 10000000*X*L^6) :
    m*b^2 ≤ 10000000*X*L^6 ∨ m^2 ≤ 1600000000000000*X*L^12 := by
  let T := min b X.sqrt.sqrt
  have ht : 3 ≤ T := le_min hb (fourth_root.mpr hx)
  have htx : T^4 ≤ X := fourth_root.mp (min_le_right ..)
  by_cases hwide : 4*T ≤ m
  · have hs := ls T ht (min_le_left ..) htx hwide
    rcases le_total b X.sqrt.sqrt with h | h
    · left
      rwa [show T = b from min_eq_left h] at hs
    right
    have hupper : X ≤ 16*T^4 := calc
      X ≤ (T+1)^4 := le_of_lt (lt_of_not_ge fun e => by
        have hbound := fourth_root.mpr e
        rw [show T = X.sqrt.sqrt from min_eq_right h] at hbound
        omega)
      _ ≤ (2*T)^4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16*T^4 := by ring
    apply Nat.le_of_mul_le_mul_right _ (show 0 < X by omega)
    calc
      m^2 * X ≤ m^2 * (16*T^4) := Nat.mul_le_mul_left _ hupper
      _ = 16*(m*T^2)^2 := by ring
      _ ≤ 16*(10000000*X*L^6)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
      _ = 1600000000000000*X*L^12*X := by ring
  · right
    have hsq : T^2 ≤ T^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp : 1 ≤ L^12 := Nat.one_le_pow 12 L hl
    calc
      m^2 ≤ (4*T)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 16*T^2 := by ring
      _ ≤ 1600000000000000 * X := Nat.mul_le_mul (by decide) (hsq.trans htx)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hp

end Erdos432.Large

end

/-! ## Logs -/

section

/-! Conversion between binary length and the natural logarithm, and
absorption of a fixed logarithmic power into a positive real power. -/

namespace Erdos432.Large

open Filter

theorem length_bound (X : ℕ) (hx : 2 ≤ X) :
    ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 4*Real.log X := by
  have htwo : (1 : ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
    norm_num
  have hlog : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hh := Real.natLog_le_logb X 2
  rw [Real.logb, Nat.cast_ofNat, le_div_iff₀ (by linarith : 0 < Real.log 2)] at hh
  rw [Nat.cast_add, Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X))]

theorem power_small (r : ℕ) (δ : ℝ) (hd : 0 < δ) (C : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop, C * (Real.log X)^r < (X:ℝ)^δ := by
  have h := ((isLittleO_log_rpow_rpow_atTop (r : ℝ) hd).const_mul_left C).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 0] with X hX hx
  have hp : 0 < (X : ℝ)^δ := Real.rpow_pos_of_pos (by exact_mod_cast hx) _
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos hp] at hX
  exact lt_of_le_of_lt ((le_abs_self _).trans hX) (by linarith)

end Erdos432.Large

end

/-! ## Unbalance -/

section

/-! A large sumset forces recurrent cutoffs with both sides near square root size. -/
namespace Erdos432.Large
open Filter Asymptotics

def balanced (A B : Set ℕ) (m X : ℕ) : Prop :=
  (max (Sift.side A X) (Sift.side B X))^2 ≤
    (1600000000000000*4^12:ℝ)*X*(Real.log X)^12 ∧
  (X:ℝ) ≤ (1600000000000000*4^12:ℝ)*
    (min (Sift.side A X) (Sift.side B X))^2*(Real.log X)^(2*m+12)

theorem frequently_balanced {A B : Set ℕ}
    (h : ∀ m : ℕ, ∀ᶠ X : ℕ in atTop,
      gauge m X ≤ Sift.side A X * Sift.side B X → balanced A B m X)
    (v : Valid A B) {m : ℕ} (hf : ¬ growth A B =o[atTop] gauge m) :
    ∃ᶠ X : ℕ in atTop, balanced A B (m+1) X := by
  obtain ⟨s,hs,hu,_,_⟩ := Sift.two_large_diagonal v hf
  intro hn
  obtain ⟨i,hi,hni⟩ := (hs.tendsto_atTop.eventually ((h (m+1)).and hn)).exists
  exact hni (hi ((hu i).trans (Truncation.growth_le_product A B (s i))))

theorem growth_of_unbalanced {A B : Set ℕ}
    (h : ∀ m : ℕ, ∀ᶠ X : ℕ in atTop,
      gauge m X ≤ Sift.side A X * Sift.side B X → balanced A B m X)
    (v : Valid A B) (hs : ∀ m : ℕ, ∀ᶠ X : ℕ in atTop, ¬ balanced A B m X)
    (m : ℕ) : growth A B =o[atTop] gauge m := by
  by_contra hf
  exact frequently_balanced h v hf (hs (m+1))

end Erdos432.Large

end

/-! ## Balance -/

section

namespace Erdos432.Large
open Sift Truncation Filter
open scoped Pointwise

private theorem ordered_bound {A B : Set ℕ} (h : (A+B).Pairwise Nat.Coprime)
    (X L : ℕ) (hx : 81 ≤ X) (hl : 1 ≤ L) (hu : X ≤ 2^L)
    (hb : 3 ≤ (cut B X).card) (hs : (cut B X).card ≤ (cut A X).card) :
    side A X * side B X ^2 ≤ 10000000*(X:ℝ)*(L:ℝ)^6 ∨
    side A X ^2 ≤ 1600000000000000*(X:ℝ)*(L:ℝ)^12 := by
  have hp : ((cut A X : Set ℕ) + (cut B X : Set ℕ)).Pairwise Nat.Coprime := by
    apply h.mono
    intro s hs'
    obtain ⟨a,ha,b,hb',rfl⟩ := Set.mem_add.mp hs'
    exact Set.mem_add.mpr ⟨a,(mem_cut.mp ha).1,b,(mem_cut.mp hb').1,rfl⟩
  have hd := dichotomy _ _ _ _ hb hs hx hl fun T =>
    sieve (cut A X) (cut B X) X L T hl hu (fun _ h => (mem_cut.mp h).2)
      (fun _ h => (mem_cut.mp h).2) hp
  unfold side
  exact_mod_cast hd

private theorem either_bound {A B : Set ℕ} (h : (A+B).Pairwise Nat.Coprime)
    (X L : ℕ) (hx : 81 ≤ X) (hl : 1 ≤ L) (hu : X ≤ 2^L)
    (ha : 3 ≤ (cut A X).card) (hb : 3 ≤ (cut B X).card) :
    max (side A X) (side B X) * min (side A X) (side B X) ^2 ≤ 10000000*(X:ℝ)*(L:ℝ)^6 ∨
    max (side A X) (side B X) ^2 ≤ 1600000000000000*(X:ℝ)*(L:ℝ)^12 := by
  rcases le_total (side B X) (side A X) with e|e
  · rw [max_eq_left e, min_eq_right e]
    exact ordered_bound h X L hx hl hu hb (Nat.cast_le.mp e)
  rw [max_eq_right e, min_eq_left e]
  rw [add_comm] at h
  exact ordered_bound h X L hx hl hu ha (Nat.cast_le.mp e)

private theorem sizes {M b x u l : ℝ} (m : ℕ) (hx : 0 < x) (hl : 0 < l)
    (hu : 0 ≤ u) (hul : u ≤ 4*l) (hb : 0 ≤ b) (hp : x ≤ b*M*l^m)
    (hs : (10000000*4^6:ℝ) * l^(m+6) < b)
    (h : M*b^2 ≤ 10000000*x*u^6 ∨ M^2 ≤ 1600000000000000*x*u^12) :
    M^2 ≤ (1600000000000000*4^12:ℝ)*x*l^12 ∧
    x ≤ (1600000000000000*4^12:ℝ)*b^2*l^(2*m+12) := by
  rcases h with h|h
  · exfalso
    apply (not_lt_of_ge (show x*b ≤ x*((10000000*4^6:ℝ)*l^(m+6)) from ?_))
    · exact mul_lt_mul_of_pos_left hs hx
    calc
      _ ≤ (b*M*l^m)*b := mul_le_mul_of_nonneg_right hp hb
      _ = M*b^2*l^m := by ring
      _ ≤ 10000000*x*(4*l)^6*l^m := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hul _) (by positivity))
      _ = _ := by ring
  have hi : M^2 ≤ (1600000000000000*4^12:ℝ)*x*l^12 := calc
    _ ≤ 1600000000000000*x*(4*l)^12 :=
      h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hul _) (by positivity))
    _ = _ := by ring
  refine ⟨hi,le_of_mul_le_mul_left ?_ hx⟩
  calc
    x*x = x^2 := (sq _).symm
    _ ≤ (b*M*l^m)^2 := pow_le_pow_left₀ hx.le hp _
    _ = M^2*(b^2*(l^m)^2) := by ring
    _ ≤ ((1600000000000000*4^12:ℝ)*x*l^12)*(b^2*(l^m)^2) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by ring

/-- For each fixed infinite pair, every large-product cutoff has both sizes
within explicit powers of log of the square root. -/
theorem force_balance {A B : Set ℕ} (v : Valid A B) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, gauge m X ≤ side A X * side B X → balanced A B m X := by
  filter_upwards [eventually_ge_atTop 81, enough v.1 3, enough v.2.1 3,
    large_product_forces_large_sides v m (m+6) (10000000*4^6)] with X hx ha hb hs hp
  have hx' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hl := Real.log_pos hx'
  refine sizes m (zero_lt_one.trans hx') hl (Nat.cast_nonneg _) (length_bound X (by omega))
    (le_min (side_nonneg A X) (side_nonneg B X)) ?_ (hs hp)
    (either_bound v.2.2 X _ hx (by omega)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le ha hb)
  rw [min_mul_max]
  exact (div_le_iff₀ (pow_pos hl _)).mp hp

end Erdos432.Large

end

/-! ## Powers -/

section

/-! At any sufficiently large balanced cutoff, both cardinalities are between
the two prescribed powers about the square root. -/
namespace Erdos432.Large
open Filter

theorem balanced_powers (A B : Set ℕ) (m : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, balanced A B m X →
      (X : ℝ)^(1/2-δ) < min (Sift.side A X) (Sift.side B X) ∧
      max (Sift.side A X) (Sift.side B X) < (X : ℝ)^(1/2+δ) := by
  let C : ℝ := 1600000000000000*4^12
  have hδ : 0 < 2*δ := by positivity
  filter_upwards [power_small (2*m+12) (2*δ) hδ C, power_small 12 (2*δ) hδ C,
    eventually_ge_atTop 1] with X hl hu hx
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := zero_lt_one.trans_le hx1
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hx1
  have hc : 0 ≤ C := by unfold C; positivity
  rintro ⟨hmax,hmin⟩
  constructor
  · apply lt_of_not_ge
    intro h
    have hs := pow_le_pow_left₀
      (le_min (Sift.side_nonneg A X) (Sift.side_nonneg B X)) h 2
    refine (lt_irrefl (X : ℝ)) ?_
    calc
      (X : ℝ) ≤ C * (min (Sift.side A X) (Sift.side B X))^2 *
          (Real.log X)^(2*m+12) := hmin
      _ = (min (Sift.side A X) (Sift.side B X))^2 * (C * (Real.log X)^(2*m+12)) :=
        by ring
      _ ≤ ((X : ℝ)^(1/2-δ))^2 * (C * (Real.log X)^(2*m+12)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ < ((X : ℝ)^(1/2-δ))^2 * (X : ℝ)^(2*δ) :=
        mul_lt_mul_of_pos_left hl (by positivity)
      _ = (X : ℝ) := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0,
          show (1/2-δ)*(↑(2:ℕ) : ℝ)+2*δ = 1 by push_cast; ring, Real.rpow_one]
  · have hs : (max (Sift.side A X) (Sift.side B X))^2 < ((X : ℝ)^(1/2+δ))^2 := calc
      _ ≤ C * X * (Real.log X)^12 := hmax
      _ = X * (C * (Real.log X)^12) := by ring
      _ < X * (X : ℝ)^(2*δ) := mul_lt_mul_of_pos_left hu hx0
      _ = ((X : ℝ)^(1/2+δ))^2 := by
        rw [← Real.rpow_mul_natCast hx0.le,
          show (1/2+δ)*(↑(2:ℕ) : ℝ) = 1+2*δ by push_cast; ring,
          Real.rpow_add hx0, Real.rpow_one]
    exact (abs_lt_of_sq_lt_sq' hs (by positivity)).2

end Erdos432.Large

end

/-! ## Consequences -/

section

/-! Power-sized deviations from the square-root regime for a fixed admissible pair. -/

namespace Erdos432.Large
open Filter Asymptotics

/-- Both sides of a sufficiently large product lie inside every fixed power
window about the square root, once the cutoff is sufficiently large. -/
theorem power_balance {A B : Set ℕ} (v : Valid A B) (m : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, gauge m X ≤ Sift.side A X * Sift.side B X →
      (X:ℝ)^(1/2-δ) < min (Sift.side A X) (Sift.side B X) ∧
      max (Sift.side A X) (Sift.side B X) < (X:ℝ)^(1/2+δ) := by
  filter_upwards [force_balance v m, balanced_powers A B m δ hd] with X h₁ h₂ h
  exact h₂ (h₁ h)

/-- An eventual gap on either side gives a saving over every fixed power of
the logarithm. The side witnessing the gap may vary with the cutoff. -/
theorem power_gap {A B : Set ℕ} (v : Valid A B) (δ : ℝ) (hd : 0 < δ)
    (hs : ∀ᶠ X : ℕ in atTop, min (Sift.side A X) (Sift.side B X) ≤ (X:ℝ)^(1/2-δ) ∨
      (X:ℝ)^(1/2+δ) ≤ max (Sift.side A X) (Sift.side B X))
    (m : ℕ) : growth A B =o[atTop] gauge m := by
  refine growth_of_unbalanced (force_balance v) v (fun k => ?_) m
  filter_upwards [hs, balanced_powers A B k δ hd] with X hX h hbal
  obtain ⟨hl,hu⟩ := h hbal
  exact hX.elim (not_le_of_gt hl) (not_le_of_gt hu)

end Erdos432.Large

end

/-! ## UpperWeighted -/

section

/-! Full Farey large sieve for arbitrary complex coefficients.
For a Fourier polynomial of degree at most X the estimate scales as
max(X,T²) over all reduced fractions of denominators up to T. -/

namespace Erdos432.Large

open Finset

noncomputable def waveW (A : Finset ℕ) (c : ℕ → ℂ) (z : ℝ) : ℂ :=
  ∑ a ∈ A, c a * e ((a : ℝ)*z)

/-- Reduced fractions in [0,1), stored as pairs (denominator,numerator). -/
def farey (T : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 T) ×ˢ (range T)).filter fun z => z.2 < z.1 ∧ z.1.Coprime z.2

theorem mem_farey {T : ℕ} {z : ℕ × ℕ} :
    z ∈ farey T ↔ 0 < z.1 ∧ z.1 ≤ T ∧ z.2 < z.1 ∧ z.1.Coprime z.2 := by
  simp only [farey, mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,_⟩,hs⟩
    exact ⟨h₁,h₂,hs⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨⟨h₁,h₂⟩,h₃.trans_le h₂⟩,h₃,h₄⟩

private theorem farey_ext {T : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ farey T) (hz' : z' ∈ farey T)
    (he : z.2 * z'.1 = z'.2 * z.1) : z = z' := by
  have hd : z.1 = z'.1 := by
    apply Nat.dvd_antisymm
    · exact (mem_farey.mp hz).2.2.2.dvd_of_dvd_mul_left (he.symm ▸ Nat.dvd_mul_left _ _)
    · exact (mem_farey.mp hz').2.2.2.dvd_of_dvd_mul_left (he ▸ Nat.dvd_mul_left _ _)
  rw [hd] at he
  exact Prod.ext hd (Nat.mul_right_cancel (mem_farey.mp hz').1 he)

private theorem farey_cross_le {T X D R : ℕ} (ht : T^2 ≤ X) (hD : D = 8*X*R)
    (f : ℕ × ℕ → ℕ) (hf : ∀ z ∈ farey T, f z * z.1 = z.2 * D)
    {z z' : ℕ × ℕ} (hz : z ∈ farey T) (hz' : z' ∈ farey T)
    (h : f z < f z' + R) : z.2 * z'.1 ≤ z'.2 * z.1 := by
  have h₁ := mem_farey.mp hz
  have h₂ := mem_farey.mp hz'
  have hd : z.1 * z'.1 ≤ X := by
    rw [sq] at ht
    exact (Nat.mul_le_mul h₁.2.1 h₂.2.1).trans ht
  have hr : R * (z.1 * z'.1) ≤ D := by
    rw [hD,Nat.mul_comm R]
    exact Nat.mul_le_mul_right _ (by omega)
  by_contra! hn
  have hlt : (z.2 * z'.1)*D < (z'.2 * z.1)*D + D := by
    calc
      _ = f z*(z.1*z'.1) := by rw [← Nat.mul_assoc, hf z hz]; ring
      _ < (f z'+R)*(z.1*z'.1) := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos h₁.1 h₂.1)
      _ = (z'.2*z.1)*D + R*(z.1*z'.1) := by
        rw [Nat.add_mul, Nat.mul_comm z.1, ← Nat.mul_assoc, hf z' hz']
        ring
      _ ≤ _ := Nat.add_le_add_left hr _
  have hge := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hn)
  rw [Nat.succ_mul] at hge
  exact (not_le_of_gt hlt) hge

private theorem farey_spacing (T X : ℕ) (hx : 0 < X) (ht : T^2 ≤ X) :
    ∃ (D R : ℕ) (f : ℕ × ℕ → ℕ),
      X < D ∧ 0 < R ∧ D = 8*X*R ∧
      (∀ z ∈ farey T, (f z : ℝ)/D = (z.2 : ℝ)/z.1 ∧ f z + R ≤ D) ∧
      Set.InjOn (fun zr => f zr.1 + zr.2)
        (↑((farey T).product (range R)) : Set ((ℕ × ℕ) × ℕ)) := by
  let R := T.factorial
  let D := 8*X*R
  let f := fun z : ℕ × ℕ => z.2 * (D / z.1)
  have hR : 0 < R := Nat.factorial_pos _
  have hD : 0 < D := Nat.mul_pos (by positivity) hR
  have hf : ∀ z ∈ farey T, f z * z.1 = z.2 * D := by
    intro z hz
    obtain ⟨hp,hpT,_⟩ := mem_farey.mp hz
    have hd : z.1 ∣ D := (Nat.dvd_factorial hp hpT).trans (Nat.dvd_mul_left R _)
    exact (Nat.mul_assoc _ _ _).trans (congrArg (z.2 * ·) (Nat.div_mul_cancel hd))
  refine ⟨D,R,f,lt_of_lt_of_le (show X < 8*X by omega) (Nat.le_mul_of_pos_right _ hR),
    hR,rfl,?_,?_⟩
  · intro z hz
    obtain ⟨hd,hdT,hn,_⟩ := mem_farey.mp hz
    constructor
    · exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast hf z hz)
    · have hd' : z.1 ≤ 8*X := by
        have htt : T ≤ T^2 := by
          rw [sq]
          exact Nat.le_mul_of_pos_right _ (hd.trans_le hdT)
        omega
      have hR' : R * z.1 ≤ D := by
        rw [Nat.mul_comm R]
        exact Nat.mul_le_mul_right _ hd'
      apply Nat.le_of_mul_le_mul_right _ hd
      rw [Nat.add_mul,hf z hz]
      exact (Nat.add_le_add_left hR' _).trans
        (by rw [← Nat.succ_mul, Nat.mul_comm D z.1]
            exact Nat.mul_le_mul_right D (Nat.succ_le_of_lt hn))
  · rintro ⟨z,s⟩ hs ⟨z',s'⟩ hs' he
    obtain ⟨hz,hs⟩ := mem_product.mp hs
    obtain ⟨hz',hs'⟩ := mem_product.mp hs'
    change f z + s = f z' + s' at he
    change z ∈ farey T at hz
    change z' ∈ farey T at hz'
    have hs₁ : s < R := mem_range.mp hs
    have hs₂ : s' < R := mem_range.mp hs'
    have h₁ := farey_cross_le ht (D:=D) (R:=R) rfl f hf hz hz' (by omega)
    have h₂ := farey_cross_le ht (D:=D) (R:=R) rfl f hf hz' hz (by omega)
    have ez := farey_ext hz hz' (le_antisymm h₁ h₂)
    subst z'
    rw [Nat.add_left_cancel he]

theorem diff_grid_weighted (D X : ℕ) (A : Finset ℕ) (hd : X < D)
    (ha : ∀ a ∈ A, a ≤ X) (c : ℕ → ℂ) :
    (∑ i ∈ range D, ‖waveW A c (((i:ℝ)+1)/D) - waveW A c ((i:ℝ)/D)‖^2)
      ≤ (D : ℝ)*(∑ a ∈ A, ‖c a‖^2)*(8*(X:ℝ)/D)^2 := by
  let w : ℕ → ℂ := fun a => c a * (e ((a : ℝ)/D) - 1)
  have h (i : ℕ) : waveW A c (((i : ℝ)+1) / D) - waveW A c ((i : ℝ) / D) =
      ∑ a ∈ A, w a * e ((a : ℝ) * ((i : ℝ)/D)) := by
    rw [waveW, waveW, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [w,add_div,mul_add,mul_one_div,e_add]
    ring
  simp only [h]
  rw [parseval_weighted D X A hd ha w, mul_assoc (D : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul]
  refine sum_le_sum fun a ha' => ?_
  unfold w
  rw [norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (e_lipschitz_zero (x := (a:ℝ)/D) (by positivity)).trans
  rw [← mul_div_assoc]
  gcongr
  exact ha a ha'

theorem farey_sieve_aux (T X : ℕ) (hx : 0 < X) (ht : T^2 ≤ X) (A : Finset ℕ)
    (ha : ∀ a ∈ A, a ≤ X) (c : ℕ → ℂ) :
    (∑ z ∈ farey T, ‖waveW A c ((z.2 : ℝ)/z.1)‖^2) ≤
      32*(X:ℝ)*∑ a ∈ A, ‖c a‖^2 := by
  obtain ⟨D,R,f,hd,hr,hD,hf,hin⟩ := farey_spacing T X hx ht
  let g (u : ℕ) := waveW A c ((u : ℝ)/D)
  have hD' : D = 2*(4*X*R) := by rw [hD]; ring
  have hs := windows (farey T) f g (4*X*R) R
    (fun z hz => (hf z hz).2.trans hD'.le) hin
  rw [← hD'] at hs
  have he : (∑ z ∈ farey T, ‖g (f z)‖^2) =
      ∑ z ∈ farey T, ‖waveW A c ((z.2:ℝ)/z.1)‖^2 :=
    sum_congr rfl (fun z hz => by simp only [g,(hf z hz).1])
  have h0 : (∑ u ∈ range D, ‖g u‖^2) = (D:ℝ) * ∑ a ∈ A, ‖c a‖^2 :=
    parseval_weighted D X A hd ha c
  have h1 : (∑ u ∈ range D, ‖g (u+1)-g u‖^2) ≤
      (D:ℝ)*(∑ a ∈ A, ‖c a‖^2)*(8*(X:ℝ)/D)^2 := by
    simpa only [g, Nat.cast_add, Nat.cast_one] using diff_grid_weighted D X A hd ha c
  rw [h0,he] at hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr)
  refine hs.trans ?_
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1
    (show (0 : ℝ) ≤ 2 * (R : ℝ)^2 by positivity)))
  rw [hD]
  push_cast
  exact le_of_eq (by field_simp; ring)

/-- Large sieve over the entire Farey set, with arbitrary complex coefficients. -/
theorem full_large_sieve (X T : ℕ) (A : Finset ℕ) (ha : ∀ a ∈ A, a ≤ X)
    (c : ℕ → ℂ) :
    (∑ z ∈ farey T, ‖waveW A c ((z.2 : ℝ)/z.1)‖^2) ≤
      32 * max (X:ℝ) ((T:ℝ)^2) * ∑ a ∈ A, ‖c a‖^2 := by
  by_cases hT : T = 0
  · subst T
    simp only [farey,range_zero,product_empty, filter_empty, sum_empty]
    positivity
  have hx : 0 < max X (T^2) := lt_of_lt_of_le (by positivity : 0 < T^2) (le_max_right _ _)
  simpa only [Nat.cast_max,Nat.cast_pow] using
    farey_sieve_aux T (max X (T^2)) hx (le_max_right _ _) A
      (fun a h => (ha a h).trans (le_max_left _ _)) c

end Erdos432.Large

end

/-! ## UpperEnergy -/

section

/-! Fourth moments and the finite Fourier truncation bound. -/
namespace Erdos432.Large

open Finset

def pairSums (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image (fun z => z.1 + z.2)

def pairCount (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun z => z.1 + z.2 = n).card

/-- Ordered additive quadruples, counted by their common sum. -/
def additiveEnergy (A : Finset ℕ) : ℕ :=
  ∑ n ∈ pairSums A, pairCount A n ^ 2

theorem wave_square (A : Finset ℕ) (u : ℝ) :
    waveW (pairSums A) (fun n => (pairCount A n : ℂ)) u = wave A u ^ 2 := by
  have h : ∀ z ∈ A ×ˢ A, z.1 + z.2 ∈ pairSums A := fun z hz => mem_image_of_mem _ hz
  have hh := sum_fiberwise_of_maps_to' (g := fun z : ℕ × ℕ => z.1 + z.2) h
    (fun n => e ((n:ℝ)*u))
  simp only [sum_const,nsmul_eq_mul, sum_product,Nat.cast_add,add_mul,e_add] at hh
  simpa only [waveW, pairCount, wave, sq, sum_mul_sum] using hh

/-- The convolution large sieve with its exact additive-energy factor. -/
theorem fourth_moment (X T : ℕ) (A : Finset ℕ) (ha : ∀ a ∈ A, a ≤ X) :
    (∑ z ∈ farey T, ‖wave A ((z.2 : ℝ)/z.1)‖^4) ≤
      32 * max (2*(X:ℝ)) ((T:ℝ)^2) * (additiveEnergy A : ℝ) := by
  have hh : ∀ n ∈ pairSums A, n ≤ 2*X := by
    intro n hn
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨ha',hb'⟩ := mem_product.mp hz
    rw [two_mul]
    exact Nat.add_le_add (ha _ ha') (ha _ hb')
  have hs := full_large_sieve (2*X) T (pairSums A) hh (fun n => (pairCount A n : ℂ))
  simpa only [wave_square, norm_pow, ← pow_mul, show 2*2=4 by rfl,
    additiveEnergy,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_pow,Complex.norm_natCast]
    using hs

/-- A test of squared mass at most 4 per denominator, restricted to D.
For probability weights bounded by M each, the fourth power of its total
absolute contribution is controlled by the number of discarded coordinates. -/
theorem truncation_bound (X T : ℕ) (A : Finset ℕ) (ha : ∀ a ∈ A, a ≤ X)
    (D : Finset (ℕ × ℕ)) (hD : D ⊆ farey T) (c : ℕ × ℕ → ℂ) (ν : ℕ → ℝ) (M : ℝ)
    (hν : ∀ q ∈ Icc 1 T, 0 ≤ ν q ∧ ν q ≤ M)
    (hν' : ∑ q ∈ Icc 1 T, ν q ≤ 1)
    (hc : ∀ q ∈ Icc 1 T, ∑ z ∈ D.filter (fun z => z.1 = q), ‖c z‖^2 ≤ 4) :
    (∑ z ∈ D, ν z.1 * ‖c z‖ * ‖wave A ((z.2:ℝ)/z.1)‖)^4 ≤
      512 * M^2 * D.card * max (2*(X:ℝ)) ((T:ℝ)^2) * additiveEnergy A := by
  let w (z : ℕ × ℕ) := ‖wave A ((z.2:ℝ)/z.1)‖
  have hm : ∀ z ∈ D, z.1 ∈ Icc 1 T := by
    intro z hz
    obtain ⟨h1,h2,_⟩ := mem_farey.mp (hD hz)
    exact mem_Icc.mpr ⟨h1,h2⟩
  have h1 : (∑ z ∈ D, (ν z.1 * ‖c z‖)^2) ≤ 4 * |M| := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hm (fun z => (ν z.1 * ‖c z‖)^2)]
    calc
      _ ≤ ∑ q ∈ Icc 1 T, (4 * |M|) * ν q := by
        refine sum_le_sum fun q hq => ?_
        calc
          _ = (ν q)^2 * ∑ z ∈ D.filter (fun z => z.1 = q), ‖c z‖^2 := by
            rw [mul_sum]
            refine sum_congr rfl fun z hz => ?_
            rw [mul_pow,(mem_filter.mp hz).2]
          _ ≤ (ν q)^2 * 4 := mul_le_mul_of_nonneg_left (hc q hq) (sq_nonneg _)
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_right
              ((hν q hq).2.trans (le_abs_self _)) (hν q hq).1
            linarith only [hh]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) hν'
  have h2 : (∑ z ∈ D, w z^2)^2 ≤ (D.card:ℝ) * ∑ z ∈ D, w z^4 := by
    rw [show (∑ z ∈ D, w z^4) = ∑ z ∈ D, (w z^2)^2 from
      sum_congr rfl (fun z _ => by ring)]
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (fun z => w z^2)
  have h4 : (∑ z ∈ D, w z^4) ≤ 32 * max (2*(X:ℝ)) ((T:ℝ)^2) * additiveEnergy A := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hD (fun z _ _ => ?_)) (fourth_moment X T A ha)
    unfold w
    positivity
  have h0 := sum_mul_sq_le_sq_mul_sq D (fun z => ν z.1 * ‖c z‖) w
  rw [show 4 = 2*2 by rfl, pow_mul]
  calc
    _ ≤ ((4 * |M|) * (∑ z ∈ D, w z^2))^2 := by
      apply pow_le_pow_left₀ (sq_nonneg _)
      exact h0.trans (mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => sq_nonneg _))
    _ = (4 * |M|)^2 * (∑ z ∈ D, w z^2)^2 := by rw [mul_pow]
    _ ≤ (4 * |M|)^2 * ((D.card:ℝ) * (32 * max (2*(X:ℝ)) ((T:ℝ)^2) * additiveEnergy A)) :=
      mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (sq_nonneg _)
    _ = _ := by rw [mul_pow,sq_abs]; ring

end Erdos432.Large

end

/-! ## Discrepancy -/

section

namespace Erdos432.Leak
open Finset Real

private theorem log_increment (x : ℝ) (hx : 0 < x) :
    x * (log (x+1) - log x) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < x+1 by positivity) hx)
  rw [Real.log_div (by positivity) hx.ne', add_div, div_self hx.ne'] at h
  rw [mul_comm, ← le_div_iff₀ hx]
  linarith

private theorem log_factorial_lb (N : ℕ) (hn : 1 ≤ N) :
    (N:ℝ) * (log N - 1) ≤ log N.factorial := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hf.ne']
    push_cast
    linarith [log_increment n h]

private theorem tail_lb (N : ℕ) (hn : 1 ≤ N) :
    (∑ k ∈ Icc 2 N, (log k / ((k:ℝ)-1) - log k / (k:ℝ))) +
      (2+log N)/(N:ℝ) ≤ 2 := by
  induction N, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have h' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    rw [add_sub_cancel_right]
    have ht : log ((n:ℝ)+1) / n - log ((n:ℝ)+1) / (n+1) +
        (2+log ((n:ℝ)+1))/(n+1) ≤ (2+log n)/n := by
      rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_div,add_sub_cancel_right]
      apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*((n:ℝ)+1) by positivity)
      rw [mul_add]
      rw [mul_assoc, mul_assoc (n:ℝ), mul_assoc (n:ℝ), mul_div_cancel₀ _ (by positivity)]
      rw [mul_left_comm (n:ℝ) ((n:ℝ)+1), mul_div_cancel₀ _ h.ne',
        mul_left_comm (n:ℝ) ((n:ℝ)+1), mul_div_cancel₀ _ h.ne']
      have hi := log_increment n h
      have hj : log ((n:ℝ)+1) - log n ≤ 1 := by
        by_cases he : log ((n:ℝ)+1) - log n ≤ 0
        · linarith
        exact (le_mul_of_one_le_left (le_of_not_ge he) h').trans hi
      linarith
    linarith

private theorem prime_factorial_le {N p : ℕ} (hp : p.Prime)
    (hd : p ∣ N.factorial) : p ≤ N := by
  induction N with
  | zero => exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | succ n ih =>
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact Nat.le_of_dvd (Nat.succ_pos _) h
    · exact (ih h).trans (Nat.le_succ _)

private theorem log_factorial_ub (N : ℕ) :
    log N.factorial ≤ (N:ℝ) * ∑ p ∈ small N, log p / ((p:ℝ)-1) := by
  have hs : N.factorial.primeFactors = small N := by
    ext p
    rw [Nat.mem_primeFactors, mem_small]
    exact ⟨fun h => ⟨h.1,prime_factorial_le h.1 h.2.1⟩,
      fun h => ⟨h.1,Nat.dvd_factorial h.1.pos h.2,Nat.factorial_ne_zero _⟩⟩
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,hs,mul_sum]
  apply sum_le_sum
  intro p h
  have hp := (mem_small.mp h).1
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hpos : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have ha : (p-1) * padicValNat p N.factorial ≤ N := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have hb := Nat.cast_le (α := ℝ) |>.mpr ha
  rw [Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one,mul_comm] at hb
  rw [Nat.factorization_def _ hp, ← mul_div_assoc, le_div_iff₀ hpos, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hb hl

/-- A lower bound for the first weighted prime sum, with an absolute error. -/
theorem mertens_lower (N : ℕ) (hN : 1 ≤ N) :
    log N - 3 ≤ ∑ p ∈ small N, log p / p := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have h₁ := le_of_mul_le_mul_left ((log_factorial_lb N hN).trans (log_factorial_ub N)) hp
  have h₂ := tail_lb N hN
  have h₃ : 0 ≤ (2 + log N)/(N:ℝ) := div_nonneg
    (add_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN))) hp.le
  have hs : small N ⊆ Icc 2 N :=
    fun _ h => mem_Icc.mpr ⟨(mem_small.mp h).1.two_le,(mem_small.mp h).2⟩
  have ht : (∑ p ∈ small N, (log p / ((p:ℝ)-1) - log p / (p:ℝ))) ≤
      ∑ p ∈ Icc 2 N, (log p / ((p:ℝ)-1) - log p / (p:ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro p h _
    have hpos : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp h).1
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left
      (Real.log_nonneg (by linarith)) (by linarith) (by linarith))
  rw [sum_sub_distrib] at ht
  linarith only [ht,h₁,h₂,h₃]

private theorem log_prime_sum_ub {Q X : ℕ} (hq : Q ≤ X) :
    (∑ p ∈ small Q, log p) ≤ (Q:ℝ) * log X := by
  have hl : 0 ≤ log X := by
    by_cases h : X = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small_card Q)) hl)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun p h =>
    Real.log_le_log (Nat.cast_pos.mpr (mem_small.mp h).1.pos)
      (Nat.cast_le.mpr ((mem_small.mp h).2.trans hq)))

private theorem diag_error {Q X : ℕ} (hq : Q ≤ X) {E F : Finset ℕ}
    (he : E.Nonempty) (hf : F.Nonempty)
    (heq : (Q:ℝ) * log X ≤ E.card) (hfq : (Q:ℝ) * log X ≤ F.card) :
    (∑ p ∈ small Q, log p)*(5/(E.card:ℝ) + 1/(F.card:ℝ)) ≤ 6 := by
  have he' : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr he)
  have hf' : (0:ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hf)
  have hh := log_prime_sum_ub hq
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
  have h₁ : (∑ p ∈ small Q, log p)*5/(E.card:ℝ) ≤ 5 := by
    rw [div_le_iff₀ he',mul_comm]
    gcongr
    exact hh.trans heq
  have h₂ : (∑ p ∈ small Q, log p)*1/(F.card:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hf',mul_one,one_mul]
    exact hh.trans hfq
  linarith only [h₁,h₂]

/-- Explicit O(log log X) bound valid for *every* pair of subpopulations
of two truncations, with the reference classes fixed by the full second set. -/
theorem discrepancy_truncated {A B : Set ℕ} (v : Valid A B)
    {X Q b : ℕ} (hX : 1 < X) (hQ : 1 ≤ Q) (hq : Q ≤ X)
    (hscale : (X:ℝ) ≤ (Q:ℝ)^2 * (log X)^(2*b))
    {E F : Finset ℕ} (he : E ⊆ Truncation.cut A X) (hf : F ⊆ Truncation.cut B X)
    (heq : (Q:ℝ) * log X ≤ E.card) (hfq : (Q:ℝ) * log X ≤ F.card) :
    (∑ p ∈ small Q, discrepancy E F (Truncation.cut B X) p * log p) ≤
      4*(b:ℝ)*log (log X)+18 := by
  have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq' : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hl : 0 < log X := Real.log_pos (by exact_mod_cast hX)
  have he' := card_pos.mp (Nat.cast_pos.mp ((mul_pos hq' hl).trans_le heq))
  have hf' := card_pos.mp (Nat.cast_pos.mp ((mul_pos hq' hl).trans_le hfq))
  have hc (p) (h : p ∈ small Q) : ConditionC E (Truncation.cut B X)
      (fun x : ℕ => (x : ZMod p)) (fun y : ℕ => - (y : ZMod p)) := by
    apply conditionC _ (mem_small.mp h).1
    apply v.2.2.mono
    intro n hn
    obtain ⟨a,ha,d,hd,rfl⟩ := Set.mem_add.mp hn
    exact Set.add_mem_add (Truncation.mem_cut.mp (he ha)).1 (Truncation.mem_cut.mp hd).1
  have ht := discrepancy_budget he' hf' hf (show 0 < X by omega) (show 0 < X by omega)
    (fun _ h _ _ => (Truncation.mem_cut.mp (he h)).2.trans (Nat.le_add_left _ _))
    (fun _ h _ _ => (Truncation.mem_cut.mp (hf h)).2.trans (Nat.le_add_left _ _))
    (fun _ h => (mem_small.mp h).1) hc
  have hs := Real.log_le_log hx' hscale
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hs
  push_cast at hs
  linarith only [ht,hs,mertens_lower Q hQ,diag_error hq he' hf' heq hfq]

/-- The average over the reference set is zero by convention if the set is empty. -/
noncomputable def testError {γ : Type*} [Fintype γ] [DecidableEq γ]
    (E : Finset ℕ) (f : ℕ → γ) (S : Finset γ) (g : γ → ℝ) : ℝ :=
  (∑ z, ((freq E f z : ℝ) / E.card) * g z) - (∑ z ∈ S, g z)/S.card

theorem testError_sq {γ : Type*} [Fintype γ] [DecidableEq γ]
    (E : Finset ℕ) (f : ℕ → γ) (S : Finset γ) (p : ℕ) (g : γ → ℝ)
    (he : E.Nonempty) (hp : Fintype.card γ = p) (hg : ∀ z, |g z| ≤ 1) :
    testError E f S g ^ 2 ≤ 4 * (p:ℝ) * gapSq E f S p := by
  let t := (∑ z ∈ S, g z)/(S.card:ℝ)
  have h₁ : |t| ≤ 1 := by
    by_cases h : S = ∅
    · simp [t,h]
    have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    unfold t
    rw [abs_div,abs_of_pos hs, div_le_iff₀ hs, one_mul]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun z _ => hg z)).trans (by simp))
  have hs : ∑ z ∈ S, (g z - t)/2 = 0 := by
    by_cases h : S = ∅
    · simp [h]
    have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold t
    rw [mul_div_cancel₀ _ hs.ne',sub_self,zero_mul]
  have hc : (E.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr he)).ne'
  have ha : (∑ z, (freq E f z : ℝ) / E.card) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, sum_freq, mul_inv_cancel₀ hc]
  have hb : (∑ z, (if z ∈ S then 2/(p:ℝ) else 0) * ((g z - t)/2)) = 0 := by
    simp only [ite_mul,zero_mul, sum_ite_mem, univ_inter, ← mul_sum, hs,mul_zero]
  have h := bias_test E f S (fun z => (g z - t)/2) p hp (fun z => by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
    linarith only [abs_sub (g z) t, h₁,hg z])
  simp only [sub_mul, sum_sub_distrib, hb,sub_zero] at h
  have hcalc : (∑ z, ((freq E f z : ℝ) / E.card) * ((g z - t)/2)) =
      testError E f S g / 2 := by
    simp only [← mul_div_assoc,mul_sub]
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib]
    simp only [div_eq_mul_inv, ← sum_mul] at ha
    rw [ha,one_mul]
    rfl
  rw [hcalc] at h
  unfold gapSq
  linarith only [h]

noncomputable def twoTests (E F D : Finset ℕ) (p : ℕ) (g k : ZMod p → ℝ) : ℝ :=
  if hp : 0 < p then
    letI : NeZero p := ⟨hp.ne'⟩
    let S := (D.image fun x : ℕ => - (x : ZMod p))ᶜ
    testError E (fun x => (x : ZMod p)) S g ^ 2 +
    testError F (fun x => - (x : ZMod p)) Sᶜ k ^ 2
  else 0

/-- Uniform test error against the true uniform measures on the two complementary sets.
The tests may depend on each prime separately. -/
theorem tests_truncated {A B : Set ℕ} (v : Valid A B)
    {X Q b : ℕ} (hX : 1 < X) (hQ : 1 ≤ Q) (hq : Q ≤ X)
    (hscale : (X:ℝ) ≤ (Q:ℝ)^2 * (log X)^(2*b))
    {E F : Finset ℕ} (he : E ⊆ Truncation.cut A X) (hf : F ⊆ Truncation.cut B X)
    (heq : (Q:ℝ) * log X ≤ E.card) (hfq : (Q:ℝ) * log X ≤ F.card)
    (g k : (p : ℕ) → ZMod p → ℝ)
    (hg : ∀ p ∈ small Q, ∀ z, |g p z| ≤ 1) (hk : ∀ p ∈ small Q, ∀ z, |k p z| ≤ 1) :
    (∑ p ∈ small Q, twoTests E F (Truncation.cut B X) p (g p) (k p) * (log p/p)) ≤
      16*(b:ℝ)*log (log X)+72 := by
  have hq' : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hl : 0 < log X := Real.log_pos (by exact_mod_cast hX)
  have he' := card_pos.mp (Nat.cast_pos.mp ((mul_pos hq' hl).trans_le heq))
  have hf' := card_pos.mp (Nat.cast_pos.mp ((mul_pos hq' hl).trans_le hfq))
  let D := Truncation.cut B X
  have hs : (∑ p ∈ small Q, twoTests E F D p (g p) (k p) * (log p/p)) ≤
      4 * ∑ p ∈ small Q, discrepancy E F D p * log p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpr := (mem_small.mp hp).1
    letI : NeZero p := ⟨hpr.ne_zero⟩
    let S := (D.image fun x : ℕ => - (x : ZMod p))ᶜ
    have ht : twoTests E F D p (g p) (k p) ≤ 4 * p * discrepancy E F D p := by
      rw [twoTests, dif_pos hpr.pos, discrepancy, dif_pos hpr.pos]
      dsimp only
      rw [mul_add]
      exact add_le_add (testError_sq E _ S p (g p) he' (ZMod.card _) (hg p hp))
        (testError_sq F _ Sᶜ p (k p) hf' (ZMod.card _) (hk p hp))
    have hn : 0 ≤ log p / p := div_nonneg (Real.log_nonneg
      (by exact_mod_cast hpr.pos)) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_right ht hn).trans ?_
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
    exact le_of_eq (by rw [mul_assoc,mul_assoc,mul_left_comm (p:ℝ),mul_div_cancel₀ _ hp'.ne'])
  unfold D at hs
  linarith only [hs,discrepancy_truncated v hX hQ hq hscale he hf heq hfq]

end Erdos432.Leak

end

/-! ## Score -/

section

namespace Erdos432.Large
open Finset

noncomputable def score (E : Finset ℕ) (p : ℕ) : ℝ :=
  (p:ℝ) * (Leak.sameResidue E p : ℝ) / (E.card:ℝ)^2

end Erdos432.Large

end

/-! ## Global -/

section

/-! Summing a local score inequality gives a contradiction at the long prime cutoff. -/
namespace Erdos432.Large
open Finset

private def longPrimes (Q : ℕ) := (Leak.small Q).filter (200 < ·)

private theorem long_mem {Q p : ℕ} (h : p ∈ longPrimes Q) :
    p.Prime ∧ 200 < p ∧ p ≤ Q := by
  obtain ⟨h,hp⟩ := mem_filter.mp h
  exact ⟨(Leak.mem_small.mp h).1,hp,(Leak.mem_small.mp h).2⟩

private theorem long_weight (Q : ℕ) (hq : 1 ≤ Q) :
    Real.log Q - 203 ≤ ∑ p ∈ longPrimes Q, Real.log p / p := by
  let P := (Leak.small Q).filter (fun p => ¬ 200 < p)
  have hs : P ⊆ Leak.small 200 := by
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact Leak.mem_small.mpr ⟨(Leak.mem_small.mp hp).1,le_of_not_gt hl⟩
  have hc : (P.card:ℝ) ≤ 200 := by
    exact_mod_cast (card_le_card hs).trans (Leak.small_card 200)
  have hu : (∑ p ∈ P, Real.log p / p) ≤ 200 := by
    refine le_trans ?_ hc
    calc
      _ ≤ ∑ _ ∈ P, (1:ℝ) := by
        apply sum_le_sum
        intro p hp
        have hpos : (0:ℝ) < p := Nat.cast_pos.mpr (Leak.mem_small.mp (hs hp)).1.pos
        rw [div_le_iff₀ hpos]
        linarith only [Real.log_le_sub_one_of_pos hpos]
      _ = _ := by simp
  have he : (∑ p ∈ longPrimes Q, Real.log p / p) + (∑ p ∈ P, Real.log p / p) =
      ∑ p ∈ Leak.small Q, Real.log p / p :=
    sum_filter_add_sum_filter_not _ (200 < ·) _
  linarith only [he,hu,Leak.mertens_lower Q hq]

private theorem long_upper {X Q : ℕ} {E : Finset ℕ}
    (hx : 2 ≤ X) (hq : 1 ≤ Q) (hu : Q ≤ X) (he : 100000000 * Q ≤ E.card)
    (hb : ∀ a ∈ E, a ≤ 2*X) :
    (∑ p ∈ longPrimes Q, Leak.weighted E p) ≤ 1.00000001 * Real.log X + 1 := by
  have hn : E.Nonempty := card_pos.mp (by omega)
  have hp (p) (h : p ∈ longPrimes Q) := (long_mem h).1
  have hw := Leak.weighted_upper hn hp (show 0 < 2*X by omega)
    (fun _ h _ _ => (hb _ h).trans (Nat.le_add_left _ _))
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hs : (∑ p ∈ longPrimes Q, Real.log p) ≤ (Q:ℝ) * Real.log X := by
    have hc : (longPrimes Q).card ≤ Q :=
      (card_filter_le _ _).trans (Leak.small_card Q)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hl)
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun p h =>
      Real.log_le_log (Nat.cast_pos.mpr (hp p h).pos)
        (Nat.cast_le.mpr ((long_mem h).2.2.trans hu)))
  have he' : (100000000:ℝ) * Q ≤ E.card := by exact_mod_cast he
  have hdiag : (∑ p ∈ longPrimes Q, Real.log p)*(1/(E.card:ℝ)) ≤ 0.00000001*Real.log X := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn))]
    linarith only [hs,mul_le_mul_of_nonneg_right he' hl]
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at hw
  linarith only [hw,hdiag,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

private theorem score_weight (E : Finset ℕ) (p : ℕ) (h : p.Prime) :
    score E p * (Real.log p / p) = Leak.weighted E p := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr h.pos
  unfold score Leak.weighted
  rw [mul_div_assoc,mul_right_comm,mul_div_cancel₀ _ hp.ne',mul_comm]

theorem global_impossible (X Q : ℕ) (H B : Finset ℕ) (F : ℕ → Finset ℕ)
    (hx : 2 ≤ X) (hq : 1 ≤ Q) (hu : Q ≤ X)
    (hl : 0.4999998 * Real.log X + 10000 ≤ Real.log Q)
    (hh : 100000000 * Q ≤ H.card) (hb : 100000000 * Q ≤ B.card)
    (hf : ∀ t ∈ H, 100000000 * Q ≤ (F t).card)
    (hH : ∀ t ∈ H, t ≤ 2*X) (hB : ∀ b ∈ B, b ≤ 2*X)
    (hF : ∀ t ∈ H, ∀ a ∈ F t, a ≤ 2*X)
    (h : ∀ p : ℕ, p.Prime → 200 < p → p ≤ Q →
      4.000006 * (H.card:ℝ) ≤
      (H.card:ℝ) * (score B p + 0.000001 * score H p) + ∑ t ∈ H, score (F t) p) :
    False := by
  have hp (p) (hmem : p ∈ longPrimes Q) :
      4.000006 * (H.card:ℝ) * (Real.log p/p) ≤
      (H.card:ℝ) * (Leak.weighted B p + 0.000001 * Leak.weighted H p) +
        ∑ t ∈ H, Leak.weighted (F t) p := by
    obtain ⟨hpr,ht,hq'⟩ := long_mem hmem
    have hn : 0 ≤ Real.log p / p := div_nonneg
      (Real.log_nonneg (by exact_mod_cast hpr.pos)) (Nat.cast_nonneg _)
    have hh' := mul_le_mul_of_nonneg_right (h p hpr ht hq') hn
    rw [add_mul, mul_assoc (H.card:ℝ), add_mul, mul_assoc (0.000001:ℝ),sum_mul] at hh'
    simpa only [score_weight _ _ hpr] using hh'
  have hs := sum_le_sum hp
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,
    sum_comm (s := longPrimes Q) (t := H)] at hs
  let U := 1.00000001 * Real.log X + 1
  have hf' : (∑ t ∈ H, ∑ p ∈ longPrimes Q, Leak.weighted (F t) p) ≤ (H.card:ℝ)*U := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun t ht => long_upper hx hq hu (hf t ht) (hF t ht))
  have hb' := long_upper hx hq hu hb hB
  have hh' := long_upper hx hq hu hh hH
  have ht : 4.000006 * (∑ p ∈ longPrimes Q, Real.log p / p) ≤ U + 0.000001 * U + U := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (show 0 < H.card by omega))
    rw [← mul_assoc,mul_comm (H.card:ℝ),mul_add (H.card:ℝ)]
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add hb' (mul_le_mul_of_nonneg_left hh' (by norm_num))) (Nat.cast_nonneg _)) hf')
  unfold U at ht
  have hn : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  linarith only [ht,hn,hl,long_weight Q hq]

end Erdos432.Large

end

/-! ## Scales -/

section

/-! An integer cutoff for the additive energy estimate, with room for
both the logarithmic error and the constant in the upper bound. -/
namespace Erdos432.Large
open Filter

theorem energy_scales : ∀ᶠ X : ℕ in Filter.atTop, ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ X ∧
    0.4999998 * Real.log X + 10000 ≤ Real.log Q ∧
    2 * (100000000:ℝ) * Q ≤ (X:ℝ)^(0.4999999:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      10000000000000000] with X hx hlog
  change 10000000000000000 ≤ Real.log X at hlog
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < X := zero_lt_one.trans_le hx1
  let Y := (X : ℝ) ^ (0.49999985 : ℝ)
  let Q := ⌊Y⌋₊
  have hy : 1 ≤ Y := Real.one_le_rpow hx1 (by norm_num)
  have hq : 1 ≤ Q := Nat.floor_pos.mpr hy
  have hq1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < Q := zero_lt_one.trans_le hq1
  have hy0 : 0 < Y := zero_lt_one.trans_le hy
  have hly : Real.log Y = 0.49999985 * Real.log X := Real.log_rpow hx0 _
  refine ⟨Q, hq, Nat.floor_le_of_le ?_, ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hx1
      (show (0.49999985 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  · have hbound : Y ≤ 2*(Q : ℝ) := by
      have h : Y < (Q : ℝ) + 1 := Nat.lt_floor_add_one Y
      linarith
    have h := Real.log_le_log hy0 hbound
    rw [Real.log_mul (by norm_num) hq0.ne'] at h
    linarith only [hlog, hly, h, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) hq0.ne', Real.log_rpow hx0]
    have h : Real.log Q ≤ Real.log Y := Real.log_le_log hq0 (Nat.floor_le hy0.le)
    norm_num
    have hc := Real.log_le_sub_one_of_pos (show (0:ℝ) < 200000000 by norm_num)
    linarith only [hlog, hly, h, hc]

end Erdos432.Large

end

/-! ## Supports -/

section

/-! Popular sums and reflected residue sets for the additive-energy estimate. -/
namespace Erdos432.Large
open Finset
open scoped Pointwise

def fibre (A : Finset ℕ) (t : ℕ) := A.filter fun a => ∃ b ∈ A, a+b=t

theorem fibre_card (A : Finset ℕ) (t : ℕ) : (fibre A t).card = pairCount A t := by
  let S := (A ×ˢ A).filter fun z => z.1 + z.2 = t
  have he : fibre A t = S.image Prod.fst := by
    ext a
    constructor
    · intro h
      obtain ⟨ha,b,hb,hab⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩
    · intro h
      obtain ⟨⟨x,y⟩,hz,rfl⟩ := mem_image.mp h
      obtain ⟨hxy,he⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact mem_filter.mpr ⟨hx,y,hy,he⟩
  rw [he]
  apply card_image_iff.mpr
  rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
  have h1 : a+b=t := (mem_filter.mp h).2
  have h2 : c+d=t := (mem_filter.mp h').2
  change a = c at he
  exact Prod.ext he (show b = d by omega)

theorem pairCount_sum (A : Finset ℕ) :
    (∑ t ∈ pairSums A, pairCount A t) = A.card^2 := by
  have h : ∀ z ∈ A ×ˢ A, z.1 + z.2 ∈ pairSums A := fun z hz => mem_image_of_mem _ hz
  have hh := sum_fiberwise_of_maps_to' (g := fun z : ℕ × ℕ => z.1 + z.2) h
    (fun _ => (1:ℕ))
  simpa [pairCount,sq] using hh

theorem large_fibres (A : Finset ℕ) (r : ℕ) (h : 2*r*A.card^2 < additiveEnergy A) :
    ∃ H : Finset ℕ, H ⊆ pairSums A ∧ r ≤ H.card ∧ ∀ t ∈ H, r ≤ (fibre A t).card := by
  let H := (pairSums A).filter fun t => r ≤ pairCount A t
  refine ⟨H,filter_subset _ _,?_,?_⟩
  · have he : additiveEnergy A ≤ H.card*A.card^2 + r*A.card^2 := by
      calc
        _ ≤ ∑ t ∈ pairSums A,
              ((if r ≤ pairCount A t then A.card^2 else 0) + r*pairCount A t) := by
          refine sum_le_sum fun t _ => ?_
          split_ifs with hr
          · have ht : pairCount A t ≤ A.card := by
              rw [← fibre_card]
              exact card_filter_le _ _
            exact (Nat.pow_le_pow_left ht 2).trans (Nat.le_add_right _ _)
          · rw [zero_add,sq]
            exact Nat.mul_le_mul_right _ (le_of_not_ge hr)
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter, sum_const,smul_eq_mul, ← mul_sum, pairCount_sum]
    by_contra! hn
    apply not_le_of_gt h
    exact he.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hn.le) _).trans
      (le_of_eq (by ring)))
  · intro t ht
    rw [fibre_card]
    exact (mem_filter.mp ht).2

def safe (B : Finset ℕ) (p : ℕ) [NeZero p] :=
  (B.image (fun b : ℕ => -(b : ZMod p)))ᶜ

variable {p : ℕ} [NeZero p]

theorem fibre_safe (A B : Finset ℕ)
    (h : ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime) (hp : p.Prime) (t : ℕ) :
    (fibre A t).card ≤ ((fibre A t).filter fun a : ℕ =>
      (a : ZMod p) ∈ safe B p ∩ (safe B p).image (fun x => (t : ZMod p) - x)).card + 2*p := by
  have hleft : Set.MapsTo (id : ℕ → ℕ) (fibre A t) (A : Set ℕ) := fun _ ha => (mem_filter.mp ha).1
  have hright : Set.MapsTo (fun a : ℕ => t-a) (fibre A t) (A : Set ℕ) := by
    intro a ha
    obtain ⟨_,b,hb,he⟩ := mem_filter.mp ha
    change t-a ∈ A
    rwa [show t-a = b by omega]
  have hle : ∀ a ∈ fibre A t, a ≤ t := by
    intro a ha
    obtain ⟨_,b,_,he⟩ := mem_filter.mp ha
    omega
  have hinj : Set.InjOn (fun a => t-a) (fibre A t) := by
    intro a ha b hb he
    have h1 := hle a ha
    have h2 := hle b hb
    change t-a = t-b at he
    omega
  obtain ⟨U,hU,hcard,havoid⟩ := Leak.pair_hits h hp hleft hright (Set.injOn_id _) hinj
  have hs (a : ℕ) (havoid' : ∀ b ∈ B, ¬ p ∣ a+b) : (a : ZMod p) ∈ safe B p := by
    apply mem_compl.mpr
    intro hn
    obtain ⟨b,hb,he⟩ := mem_image.mp hn
    apply havoid' b hb
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add, ← he, neg_add_cancel]
  refine hcard.trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro a ha
  refine mem_filter.mpr ⟨hU ha,mem_inter.mpr ⟨hs a (fun b hb => (havoid a ha b hb).1),?_⟩⟩
  refine mem_image.mpr ⟨((t-a : ℕ) : ZMod p),hs (t-a) (fun b hb => (havoid a ha b hb).2),?_⟩
  rw [Nat.cast_sub (hle a (hU ha)), sub_sub_cancel]

end Erdos432.Large

end

/-! ## Energy -/

section

/-! A local score bound on popular sums implies a power saving in additive energy. -/
namespace Erdos432.Large
open Finset Filter
open scoped Pointwise

def EnergyStep : Prop := ∀ (A B H : Finset ℕ),
  ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime → ∀ p : ℕ, p.Prime → 200 < p →
  0 < B.card → 0 < H.card → (∀ t ∈ H, 100000000 * p ≤ (fibre A t).card) →
  4.000006 * (H.card:ℝ) ≤ (H.card:ℝ) * (score B p + 0.000001 * score H p) +
    ∑ t ∈ H, score (fibre A t) p

theorem energy_of_step (h : EnergyStep) : ∀ᶠ X : ℕ in Filter.atTop, ∀ A B : Finset ℕ,
    (X:ℝ)^(0.4999999:ℝ) ≤ B.card → (∀ a ∈ A, a ≤ X) → (∀ b ∈ B, b ≤ X) →
    ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime →
    (additiveEnergy A:ℝ) ≤ (A.card:ℝ)^2 * (X:ℝ)^(0.4999999:ℝ) := by
  filter_upwards [eventually_ge_atTop 2, energy_scales] with X hx hsc
  obtain ⟨Q,hq,hu,hl,hq'⟩ := hsc
  intro A B hb hA hB hc
  have hb' : 100000000 * Q ≤ B.card := by
    have hg : (100000000:ℝ) * Q ≤ B.card := by
      linarith only [hq'.trans hb, Nat.cast_nonneg (α := ℝ) Q]
    exact_mod_cast hg
  by_contra! hn
  have he : 2*(100000000 * Q)*A.card^2 < additiveEnergy A := by
    have hg := (mul_le_mul_of_nonneg_right hq' (sq_nonneg (A.card:ℝ))).trans_lt
      (lt_of_eq_of_lt (mul_comm _ _) hn)
    rw [mul_assoc 2] at hg
    exact_mod_cast hg
  obtain ⟨H,hsub,hh,hf⟩ := large_fibres A _ he
  refine global_impossible X Q H B (fibre A) hx hq hu hl hh hb' hf ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp (hsub ht)
    obtain ⟨ha,hb₀⟩ := mem_product.mp hz
    rw [two_mul]
    exact Nat.add_le_add (hA _ ha) (hA _ hb₀)
  · intro b hb₀
    exact (hB b hb₀).trans (by omega)
  · intro t _ a ha
    exact (hA a (mem_filter.mp ha).1).trans (by omega)
  · intro p hp hp' hpq
    exact h A B H hc p hp hp' (by omega) (by omega)
      (fun t ht => (Nat.mul_le_mul_left _ hpq).trans (hf t ht))

end Erdos432.Large

end

/-! ## Periods -/

section

/-!
# Few reflections can preserve almost all of a half-sized set

Fix one such reflection. Composing it with the others produces a family
of translations of the same size. Four doublings of a family of density
at least one tenth cover the whole group by Cauchy–Davenport, contradicting
the mean intersection size over all translations.
-/

namespace Erdos432.Large
open Finset
open scoped Pointwise

variable {p : ℕ}

private theorem overlap_comp (S : Finset (ZMod p)) (f g : ZMod p → ZMod p)
    (hf : Function.Injective f) :
    (S ∩ S.image f).card + (S ∩ S.image g).card ≤ S.card + (S ∩ S.image (f ∘ g)).card := by
  let A := S ∩ S.image f
  let B := (S ∩ S.image g).image f
  have hB : B = S.image f ∩ S.image (f ∘ g) := by
    unfold B
    rw [image_inter _ _ hf, image_image]
  have hu : A ∪ B ⊆ S.image f := by
    rw [hB]
    exact union_subset inter_subset_right inter_subset_left
  have hi : A ∩ B ⊆ S ∩ S.image (f ∘ g) := by
    rw [hB]
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx₁).1, (mem_inter.mp hx₂).2⟩
  have h := Nat.add_le_add (card_le_card hu) (card_le_card hi)
  rw [card_union_add_card_inter, card_image_of_injective _ hf] at h
  rwa [card_image_of_injective _ hf] at h

private def many_hits (S : Finset (ZMod p)) (k : ℕ) (T : Finset (ZMod p)) : Prop :=
  ∀ t ∈ T, k*p ≤ 1000*(S ∩ S.image (fun x => t + x)).card

private theorem double_hits {S T : Finset (ZMod p)} {k l : ℕ}
    (hu : 1000*S.card ≤ 501*p) (h : many_hits S k T) (e : k+k = l+501) :
    many_hits S l (T+T) := by
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
  have hc := overlap_comp S (fun x => a+x) (fun x => b+x) (add_right_injective a)
  simp only [Function.comp_def, ← add_assoc] at hc
  have he := congrArg (· * p) e
  simp only [Nat.add_mul] at he
  have ha' := h a ha
  have hb' := h b hb
  omega

private theorem four_doublings (hp : p.Prime) (hp' : 200 < p) (T : Finset (ZMod p))
    (hd : p ≤ 10*T.card) :
    p ≤ #(((T+T)+(T+T))+((T+T)+(T+T))) + #(((T+T)+(T+T))+((T+T)+(T+T))) - 1 := by
  have ht : T.Nonempty := card_pos.mp (by omega)
  have ht₂ := ht.add ht
  have ht₄ := ht₂.add ht₂
  have h₁ := ZMod.cauchy_davenport hp ht ht
  have h₂ := ZMod.cauchy_davenport hp ht₂ ht₂
  have h₄ := ZMod.cauchy_davenport hp ht₄ ht₄
  omega

variable [NeZero p]

def mirrors (S : Finset (ZMod p)) : Finset (ZMod p) :=
  univ.filter fun t => 499*p ≤ 1000*(S ∩ S.image (fun x => t-x)).card

private theorem translate_sum (S : Finset (ZMod p)) :
    ∑ t : ZMod p, (S ∩ S.image (fun x => t + x)).card = S.card^2 := by
  have hi (t : ZMod p) :
      S ∩ S.image (fun x => t+x) = S.filter fun y => y ∈ S.image (fun x => t+x) := by
    ext y
    simp
  simp only [hi, card_filter]
  rw [sum_comm]
  have he (y : ZMod p) :
      univ.filter (fun t => y ∈ S.image (fun x => t+x)) = S.image (fun x => y-x) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_image, eq_comm, eq_sub_iff_add_eq]
  calc
    _ = ∑ _y ∈ S, S.card := by
      apply sum_congr rfl
      intro y _
      rw [← card_filter, he, card_image_of_injective _ sub_right_injective]
    _ = _ := by simp [pow_two]

theorem mirrors_card (hp : p.Prime) (hp' : 200 < p) (S : Finset (ZMod p))
    (hl : 499*p ≤ 1000*S.card) (hu : 1000*S.card ≤ 501*p) :
    10*(mirrors S).card < p := by
  by_contra! h
  obtain ⟨u,hu'⟩ := card_pos.mp (show 0 < (mirrors S).card by omega)
  let T := (mirrors S).image (fun t => t-u)
  have ht : p ≤ 10*T.card := by
    unfold T
    rwa [card_image_of_injective _ sub_left_injective]
  have hs : many_hits S 497 T := by
    intro t ht'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht'
    have hv' := (mem_filter.mp hv).2
    have hu'' := (mem_filter.mp hu').2
    have hc := overlap_comp S (fun x => v-x) (fun x => u-x) sub_right_injective
    simp only [Function.comp_def, sub_sub_eq_add_sub, add_sub_right_comm] at hc
    omega
  have hs₂ := double_hits (l := 493) hu hs (by decide)
  have hs₄ := double_hits (l := 485) hu hs₂ (by decide)
  have hs₈ := double_hits (l := 469) hu hs₄ (by decide)
  have hs₁₆ := double_hits (l := 437) hu hs₈ (by decide)
  let U := ((T+T)+(T+T))+((T+T)+(T+T))
  have hh : p ≤ U.card+U.card-1 := four_doublings hp hp' T ht
  have hn : U.Nonempty := card_pos.mp (by omega)
  have hcov : U+U = univ := by
    apply eq_univ_of_card
    apply le_antisymm (card_le_univ _)
    rw [ZMod.card]
    exact (le_min le_rfl hh).trans (ZMod.cauchy_davenport hp hn hn)
  have hall (t : ZMod p) (_ : t ∈ univ) :
      437*p ≤ 1000*(S ∩ S.image (fun x => t+x)).card := by
    apply hs₁₆
    change t ∈ U+U
    rw [hcov]
    exact mem_univ t
  have he := sum_le_sum hall
  rw [sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum, translate_sum] at he
  have hsq := Nat.pow_le_pow_left hu 2
  have hpos : 0 < S.card := by omega
  nlinarith only [he, hsq, Nat.pow_pos (n := 2) hpos]

end Erdos432.Large

end

/-! ## Local -/

section

namespace Erdos432.Large
open Finset
variable {p : ℕ} [NeZero p]

/-- Affine lower support to the quadratic residue-class energy. -/
theorem tangent (E : Finset ℕ) (e : ZMod p ≃ ZMod p) (R : Finset (ZMod p))
    (c : ℝ) (he : 0 < E.card) :
    2*c*((E.filter fun x : ℕ => e (x : ZMod p) ∈ R).card / (E.card:ℝ)) -
      c^2*(R.card / (p:ℝ)) ≤ score E p := by
  let f := fun x : ℕ => e (x : ZMod p)
  have h₁ : ∑ t ∈ R, Leak.freq E f t = (E.filter fun x => f x ∈ R).card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  have he' : 0 < (E.card:ℝ) := Nat.cast_pos.mpr he
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold score
  rw [Leak.sameResidue_eq_collisions, ← Leak.collisions_equiv _ _ e]
  change 2*c*((E.filter fun x => f x ∈ R).card / (E.card:ℝ)) -
    c^2*(R.card / (p:ℝ)) ≤ (p:ℝ)*((∑ t, (Leak.freq E f t)^2 : ℕ) : ℝ)/(E.card:ℝ)^2
  rw [← h₁, Nat.cast_sum, Nat.cast_sum]
  calc
    _ = ∑ t ∈ R, (2*c*(Leak.freq E f t/(E.card:ℝ)) - c^2/(p:ℝ)) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      simp only [div_eq_mul_inv, ← sum_mul]
      ring
    _ ≤ ∑ t ∈ R, (p:ℝ)*((Leak.freq E f t:ℝ)^2)/(E.card:ℝ)^2 := by
      apply sum_le_sum
      intro i _
      apply sub_nonneg.mp
      have heq : (p:ℝ)*((Leak.freq E f i:ℝ)^2)/(E.card:ℝ)^2 -
          (2*c*(Leak.freq E f i/(E.card:ℝ)) - c^2/(p:ℝ)) =
          ((p:ℝ)*Leak.freq E f i - c*E.card)^2 / ((p:ℝ)*E.card^2) := by
        field_simp
        ring
      rw [heq]
      positivity
    _ ≤ ∑ t, (p:ℝ)*((Leak.freq E f t:ℝ)^2)/(E.card:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => by positivity)
    _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, Nat.cast_pow]

end Erdos432.Large

end

/-! ## Average -/

section

/-! Averaging the cost of exceptional reflections using the score of the sum set. -/
namespace Erdos432.Large
open Finset
open scoped Pointwise

theorem from_fibres (h : ∀ (A B : Finset ℕ),
    ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime →
    ∀ (p : ℕ) [NeZero p], p.Prime → 200 < p → 0 < B.card →
    ∃ T : Finset (ZMod p), 10*T.card ≤ p ∧
      ∀ t : ℕ, 100000000 * p ≤ (fibre A t).card →
        4.0000078 ≤ score (fibre A t) p + score B p +
          (if (t : ZMod p) ∈ T then (0.000008:ℝ) else 0)) : EnergyStep := by
  intro A B H hab p hp hp' hb hh hf
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨T,ht,ht'⟩ := h A B hab p hp hp' hb
  have hs := sum_le_sum (s := H) (fun t ht => ht' t (hf t ht))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  have hh' : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hh
  have hr : (T.card:ℝ) / p ≤ 1/10 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp.pos) (by norm_num), one_mul,mul_comm]
    exact_mod_cast ht
  have htang := tangent H (Equiv.refl _) T 4 hh
  simp only [Equiv.refl_apply] at htang
  have hcost : 8 * ((H.filter fun t : ℕ => (t : ZMod p) ∈ T).card:ℝ) ≤
      (score H p + 1.6)*H.card := by
    rw [← div_le_iff₀ hh',mul_div_assoc]
    linarith only [htang,hr]
  linarith only [hs,hcost,hh']

end Erdos432.Large

end

/-! ## Reflected -/

section

namespace Erdos432.Large
open Finset
open scoped Pointwise

variable {p : ℕ} [NeZero p]

private theorem score_lower (E B : Finset ℕ) (R : Finset (ZMod p))
    (he : 100000000 * p ≤ E.card) (hb : 0 < B.card)
    (hf : E.card ≤ (E.filter fun a : ℕ => (a : ZMod p) ∈ R).card + 2*p)
    (c d : ℝ) (hc : 0 ≤ c) :
    2*c*0.99999998 + 2*d - c^2*(R.card / (p:ℝ)) -
      d^2*(1 - ((safe B p).card / (p:ℝ))) ≤ score E p + score B p := by
  have hp := NeZero.pos p
  have he' : 0 < E.card := by omega
  have he'' : 0 < (E.card:ℝ) := by positivity
  have hb' : 0 < (B.card:ℝ) := by positivity
  have hp' : 0 < (p:ℝ) := by positivity
  have he₁ := tangent E (Equiv.refl _) R c he'
  have he₂ := tangent B (Equiv.neg _) (safe B p)ᶜ d hb
  have hi : (B.filter fun x : ℕ => Equiv.neg _ (x : ZMod p) ∈ (safe B p)ᶜ) = B := by
    apply filter_true_of_mem
    intro x hx
    rw [safe, compl_compl]
    exact mem_image_of_mem _ hx
  have hh : (((safe B p)ᶜ.card:ℝ) / p) = 1 - ((safe B p).card / (p:ℝ)) := by
    rw [card_compl, Nat.cast_sub (card_le_univ _), ZMod.card, sub_div, div_self hp'.ne']
  rw [hi, div_self hb'.ne', hh] at he₂
  have hf' : (0.99999998:ℝ) ≤ (E.filter fun a : ℕ => (a : ZMod p) ∈ R).card / (E.card:ℝ) := by
    apply (le_div_iff₀ he'').mpr
    have hnat : 99999998 * E.card ≤
        100000000 * (E.filter fun a : ℕ => (a : ZMod p) ∈ R).card := by omega
    have hreal : 99999998 * (E.card:ℝ) ≤
        100000000 * ((E.filter fun a : ℕ => (a : ZMod p) ∈ R).card:ℝ) := by exact_mod_cast hnat
    linarith
  simp only [Equiv.refl_apply] at he₁
  linarith only [he₁, he₂, mul_le_mul_of_nonneg_left hf' hc]

/-- A local energy penalty, paid either on the two mirror fibres or by
the concentration of the common sums in a small family of mirrors. -/
theorem reflected_step : EnergyStep := by
  apply from_fibres
  intro A B h p inst hp hp' hb
  let S := safe B p
  let T := if 499*p ≤ 1000*S.card ∧ 1000*S.card ≤ 501*p then mirrors S else ∅
  refine ⟨T, ?_, ?_⟩
  · unfold T
    split
    · next h => exact (mirrors_card hp hp' S h.1 h.2).le
    · simp
  intro t ht
  let R := S ∩ S.image (fun x => (t : ZMod p) - x)
  have hr : R.card ≤ S.card := card_le_card inter_subset_left
  have hr' : (R.card:ℝ) / p ≤ (S.card:ℝ) / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg p)
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hscore : ∀ c d : ℝ, 0 ≤ c →
      2*c*0.99999998 + 2*d - c^2*(R.card / (p:ℝ)) -
        d^2*(1 - (S.card / (p:ℝ))) ≤ score (fibre A t) p + score B p :=
    score_lower _ B R ht hb (fibre_safe A B h hp t)
  split
  · linarith only [hr', hscore 2 2 (by norm_num)]
  next hbad =>
    by_cases hsmall : 1000 * R.card ≤ 499*p
    · have hrr : (R.card:ℝ) / p ≤ 0.499 := by
        apply (div_le_iff₀ hpp).mpr
        have : 1000 * (R.card:ℝ) ≤ 499*p := by exact_mod_cast hsmall
        linarith
      linarith only [hr', hrr, hscore 2.004 1.996 (by norm_num)]
    have hlarge : 501*p < 1000*S.card := by
      by_contra! he
      apply hbad
      unfold T
      rw [if_pos ⟨by omega,he⟩]
      exact mem_filter.mpr ⟨mem_univ _,show 499*p ≤ 1000*R.card by omega⟩
    have hss : 0.501 ≤ (S.card:ℝ) / p := by
      apply (le_div_iff₀ hpp).mpr
      have : 501*(p:ℝ) < 1000*(S.card:ℝ) := by exact_mod_cast hlarge
      linarith
    linarith only [hr',hss,hscore 1.996 2.004 (by norm_num)]

/-- This estimate is uniform in the sets, including every subset of A. -/
theorem energy_saving : ∀ᶠ X : ℕ in Filter.atTop, ∀ A B : Finset ℕ,
    (X:ℝ)^(0.4999999:ℝ) ≤ B.card → (∀ a ∈ A, a ≤ X) → (∀ b ∈ B, b ≤ X) →
    ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime →
    (additiveEnergy A:ℝ) ≤ (A.card:ℝ)^2 * (X:ℝ)^(0.4999999:ℝ) :=
  energy_of_step reflected_step

end Erdos432.Large

end

/-! ## LowerTau -/

section

/-!
Elementary divisor moment bounds with no asymptotic number theoretic input.
-/
namespace Erdos432.Lower
open Finset

noncomputable def tau (n : ℕ) : ℝ := n.divisors.card

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

lemma tau_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    tau (a*b) ≤ tau a * tau b := by
  unfold tau
  norm_cast
  rw [← card_product]
  apply card_le_card_of_surjOn (fun z : ℕ × ℕ => z.1*z.2)
  intro m hm
  obtain ⟨x,y,hx,hy,e⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hm).1
  exact ⟨(x,y), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,ha⟩,
    Nat.mem_divisors.mpr ⟨hy,hb⟩⟩, e⟩

lemma harm_bound (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, 1 / (n : ℝ)) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hu : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    rw [hu, sum_insert (by simp)]
    have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hr : 0 < ((N+1 : ℕ) : ℝ) := by positivity
    have hb := Real.log_le_sub_one_of_pos (div_pos hp hr)
    rw [Real.log_div hp.ne' hr.ne'] at hb
    have he : (N : ℝ) / ((N+1 : ℕ) : ℝ) - 1 = - (1 / ((N+1 : ℕ) : ℝ)) := by
      field_simp
    linarith

private lemma terms {n a : ℕ} (ha : a ∈ n.divisors) :
    1 ≤ a ∧ 1 ≤ n/a ∧ a*(n/a) = n := by
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp ha
  have hp : 0 < a := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  exact ⟨hp,Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp,Nat.mul_div_cancel' hd⟩

theorem convolution (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 N, ∑ a ∈ n.divisors, f a * f (n/a)) ≤
      (∑ n ∈ Icc 1 N, f n)^2 := by
  let D := (Icc 1 N).sigma Nat.divisors
  let g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun z => (z.2, z.1 / z.2)
  let G (z : ℕ × ℕ) := f z.1 * f z.2
  have hinj : Set.InjOn g (D : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨n,a⟩ hn ⟨m,b⟩ hm e
    have ha := (terms (mem_sigma.mp hn).2).2.2
    have hb := (terms (mem_sigma.mp hm).2).2.2
    change a * (n / a) = n at ha
    change b * (m / b) = m at hb
    change (a,n/a) = (b,m/b) at e
    obtain ⟨rfl,e'⟩ := Prod.mk.inj e
    have he : n = m := ha.symm.trans ((congrArg (a * ·) e').trans hb)
    rw [he]
  have hsub : D.image g ⊆ Icc 1 N ×ˢ Icc 1 N := by
    intro z hz
    obtain ⟨⟨n,a⟩,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,ha⟩ := mem_sigma.mp hn
    change a ∈ n.divisors at ha
    obtain ⟨h₁,h₂,h₃⟩ := terms ha
    have hl : n ≤ N := (mem_Icc.mp hn).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,
      (Nat.le_mul_of_pos_right a h₂).trans (h₃.le.trans hl)⟩,
      mem_Icc.mpr ⟨h₂,(Nat.div_le_self n a).trans hl⟩⟩
  calc
    _ = ∑ z ∈ D, G (g z) := by rw [sum_sigma]
    _ = ∑ z ∈ D.image g, G z := (sum_image hinj).symm
    _ ≤ ∑ z ∈ Icc 1 N ×ˢ Icc 1 N, G z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (hf _) (hf _))
    _ = _ := by
      rw [sum_product, sq, sum_mul]
      simp only [G,mul_sum]


private theorem next_moment (n m : ℕ) :
    tau n ^ (m+1) / n ≤
      ∑ a ∈ n.divisors, (tau a ^ m / a) * (tau (n/a) ^ m / (n/a : ℕ)) := by
  calc
    _ = ∑ _a ∈ n.divisors, tau n ^ m / n := by
      rw [sum_const, nsmul_eq_mul, pow_succ]
      unfold tau
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      obtain ⟨h₁,h₂,h₃⟩ := terms ha
      rw [div_mul_div_comm, ← Nat.cast_mul,h₃, ← mul_pow]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply pow_le_pow_left₀ (tau_nonneg _)
      exact (congrArg tau h₃).symm.le.trans (tau_mul a (n/a) (Nat.ne_of_gt h₁) (Nat.ne_of_gt h₂))

theorem harmonic_moment (N m : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, tau n ^ m / n) ≤ (1 + Real.log N)^(2^m) := by
  induction m with
  | zero => simpa only [pow_zero, pow_one] using harm_bound N hN
  | succ m ih =>
    rw [pow_succ 2, pow_mul]
    have hf (n : ℕ) : 0 ≤ tau n ^ m / n := div_nonneg
      (pow_nonneg (tau_nonneg n) m) (Nat.cast_nonneg _)
    exact (sum_le_sum (s := Icc 1 N) (fun n _ => next_moment n m)).trans <|
      (convolution N (fun n => tau n ^ m / n) hf).trans <|
        pow_le_pow_left₀ (sum_nonneg fun n _ => hf n) ih 2

theorem divisor_moment (N m : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, tau n ^ m) ≤ N * (1 + Real.log N)^(2^m) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (harmonic_moment N m hN) (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm (tau n ^ m)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hn).2)
    (pow_nonneg (tau_nonneg _) _)

end Erdos432.Lower

end

/-! ## LowerWeight -/

section

/-! The divisor majorant implies the second-moment estimate for each fixed family. -/
namespace Erdos432.Lower
open Finset

private theorem shifted_bound (N m h : ℕ) (hN : 1 ≤ N) (hh : h ≤ N) :
    (∑ n ∈ Icc N (2*N), tau (n+h)^m) ≤ 3*(N : ℝ) * (1+Real.log (3*N))^(2^m) := by
  have hs : (Icc N (2*N)).image (· + h) ⊆ Icc 1 (3*N) := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ n ∈ (Icc N (2*N)).image (· + h), tau n^m :=
      (sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)).symm
    _ ≤ ∑ n ∈ Icc 1 (3*N), tau n^m :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pow_nonneg (tau_nonneg _) _)
    _ ≤ _ := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using divisor_moment (3*N) m (by omega)

private theorem max_prod (n : ℕ) (H : Finset ℕ) (he : H.Nonempty) :
    (∏ b ∈ H, tau (n+b)^2)^2 ≤ ∑ b ∈ H, tau (n+b)^(4*H.card) := by
  obtain ⟨j,hj,hm⟩ := H.exists_max_image (fun b => tau (n+b)^2) he
  calc
    _ ≤ (∏ _ ∈ H, tau (n+j)^2)^2 := pow_le_pow_left₀
      (prod_nonneg (fun _ _ => sq_nonneg _)) (prod_le_prod (fun _ _ => sq_nonneg _) hm) _
    _ = tau (n+j)^(4*H.card) := by rw [prod_const,← pow_mul,← pow_mul]; ring_nf
    _ ≤ _ := single_le_sum (f := fun b => tau (n+b)^(4*H.card))
      (fun _ _ => pow_nonneg (tau_nonneg _) _) hj

theorem concentrated (N : ℕ) (hN : 1 ≤ N) (H : Finset ℕ) (he : H.Nonempty)
    (hs : ∀ b ∈ H, b ≤ N) (d : ℕ) (w : ℕ → ℝ)
    (hpos : ∀ a ∈ Icc N (2*N), 0 ≤ w a)
    (hbound : ∀ a ∈ Icc N (2*N), w a ≤ ((Real.log N)^d / N) * ∏ b ∈ H, tau (a+b)^2)
    (hL : 4 ≤ Real.log N) (hh : 3*(H.card : ℝ) ≤ Real.log N) :
    (∑ a ∈ Icc N (2*N), w a ^ 2) ≤
      (Real.log N)^(d*2 + 2^(4*H.card)*2 + 1) / (N : ℝ) := by
  let L := Real.log N
  let m := 2^(4*H.card)
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hl : 0 < L := by unfold L; linarith
  have hlog : 1+Real.log (3*(N : ℝ)) ≤ L^2 := by
    rw [Real.log_mul (by norm_num) hp.ne']
    unfold L
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hlog' : 0 ≤ 1+Real.log (3*(N : ℝ)) := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  calc
    _ ≤ ∑ a ∈ Icc N (2*N), (L^d/N)^2 * ∑ b ∈ H, tau (a+b)^(4*H.card) := by
      apply sum_le_sum
      intro a ha
      refine (pow_le_pow_left₀ (hpos a ha) (hbound a ha) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (max_prod a H he) (sq_nonneg _)
    _ ≤ (L^d/N)^2 * ((H.card : ℝ) * (3*N*(1+Real.log (3*N))^m)) := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun b hb => shifted_bound N _ b hN (hs b hb))
    _ = ((L^d)^2/N)*(3*H.card : ℝ)*(1+Real.log (3*N))^m := by
      field_simp
      ring
    _ ≤ ((L^d)^2/N)*L*(L^2)^m := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity))
        (pow_le_pow_left₀ hlog' hlog m) (pow_nonneg hlog' m) (by positivity)
    _ = _ := by
      change _ = L^(d*2 + m*2 + 1) / (N : ℝ)
      rw [← pow_mul,← pow_mul, Nat.mul_comm 2 m,pow_succ,pow_add]
      ring

end Erdos432.Lower

end

/-! ## LowerTransfer -/

section

/-! Passage from the pointwise majorant for normalized divisor weights to (L1). -/
namespace Erdos432
open Filter Finset Lower

def PointSieve : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  ∀ (G : Finset Pattern) (H : Pattern), G.Nonempty → Groups G H →
    ∃ d : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ w : ℕ → ℝ,
        (∀ a ∈ Icc N (2*N), 0 ≤ w a) ∧
        (∑ a ∈ Icc N (2*N), w a) = 1 ∧
        (∀ a ∈ Icc N (2*N), w a ≤ ((Real.log N)^d / N) * ∏ b ∈ H, tau (a+b)^2) ∧
        (∀ a ∈ Icc N (2*N), 0 < w a →
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.log (Real.log (Real.log N)) →
            ∀ t : ℕ, Odd t → ¬ p ∣ a + t^2) ∧
        ∀ K ∈ G, PrimeMarginals N w K c C

theorem from_point (h : PointSieve) : L1Sieve := by
  obtain ⟨c,C,hc,hC,hh⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  intro G H hg gh
  obtain ⟨d,hd⟩ := hh G H hg gh
  have he : H.Nonempty := by
    obtain ⟨K,hk⟩ := hg
    obtain ⟨hkh,i,_,hi⟩ := gh.2.1 K hk
    exact (show K.Nonempty from card_pos.mp (by rw [hi]; positivity)).mono hkh
  refine ⟨d*2 + 2^(4*H.card)*2 + 1,?_⟩
  filter_upwards [hd,highLog 4,highLog (3*(H.card : ℝ)),
    eventually_ge_atTop (1+H.sup id)] with N hw hl hcard hn
  obtain ⟨w,hp,ht,hb,hr,hm⟩ := hw
  refine ⟨w,hp,ht,concentrated N (by omega) H he ?_ d w hp hb hl hcard,hr,hm⟩
  intro b h
  have : b ≤ H.sup id := le_sup (f := id) h
  omega

end Erdos432

end

/-! ## LowerRaw -/

section

/-! From finite expansions in divisor sums to the normalized stage probability. -/
namespace Erdos432.Lower
open Filter Finset

noncomputable def expansion (H s : Finset ℕ) (V : ℕ → ℕ → ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ i ∈ s, ∏ b ∈ H, ∑ m ∈ (a+b).divisors, V i b m

theorem expansion_bound (H s : Finset ℕ) (V : ℕ → ℕ → ℕ → ℝ) (a : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hc : (s.card : ℝ) ≤ L)
    (hb : ∀ i ∈ s, ∀ b ∈ H, ∀ m, |V i b m| ≤ L) :
    |expansion H s V a| ≤ L^(H.card+1) * ∏ b ∈ H, tau (a+b) := by
  refine (abs_sum_le_sum_abs _ s).trans ?_
  calc
    _ ≤ (s.card : ℝ) * (L^H.card * ∏ b ∈ H, tau (a+b)) := by
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro i hi
      rw [Finset.abs_prod, ← prod_const, ← prod_mul_distrib]
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro b h
      apply (abs_sum_le_sum_abs _ _).trans
      rw [mul_comm, tau, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun m _ => hb i hi b h m)
    _ ≤ L * (L^H.card * ∏ b ∈ H, tau (a+b)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hL _)
        (prod_nonneg (fun _ _ => tau_nonneg _)))
    _ = _ := by rw [pow_succ', mul_assoc]

/-- The finite Selberg square, mass lower bound, and unnormalized prime estimates.
All auxiliary stage constants may be absorbed into an extra power of log. -/
def RawSieve : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  ∀ (G : Finset Pattern) (H : Pattern), G.Nonempty → Groups G H →
    ∃ d : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ (s : Finset ℕ) (V : ℕ → ℕ → ℕ → ℝ) (v : ℕ → ℝ),
        (s.card : ℝ) ≤ Real.log N ∧
        (∀ i ∈ s, ∀ b ∈ H, ∀ m, |V i b m| ≤ Real.log N) ∧
        (∀ a ∈ Icc N (2*N), v a = 0 ∨ v a = expansion H s V a ^ 2) ∧
        (∀ a ∈ Icc N (2*N), 0 < v a →
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.log (Real.log (Real.log N)) →
            ∀ t : ℕ, Odd t → ¬ p ∣ a + t^2) ∧
        let Z := ∑ a ∈ Icc N (2*N), v a
        (N : ℝ) / (Real.log N)^d ≤ Z ∧
        ∀ K ∈ G,
        (∀ b ∈ K, Z * (c / K.card) ≤
          ∑ a ∈ Icc N (2*N), if Nat.Prime (a+b) then v a else 0) ∧
        ∀ b ∈ K, ∀ j ∈ K, b ≠ j →
          (∑ a ∈ Icc N (2*N), if Nat.Prime (a+b) ∧ Nat.Prime (a+j) then v a else 0) ≤
            Z * (C / (K.card : ℝ)^2)

theorem point_of_raw (h : RawSieve) : PointSieve := by
  obtain ⟨c,C,hc,hC,hh⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  intro G H hg gh
  obtain ⟨d,hd⟩ := hh G H hg gh
  refine ⟨d+(H.card+1)*2,?_⟩
  filter_upwards [hd,highLog 1,eventually_ge_atTop 1] with N hw hl hn
  obtain ⟨s,V,v,hcard,hv,he,hr,hZ,hm⟩ := hw
  let Z := ∑ a ∈ Icc N (2*N), v a
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < Real.log N := zero_lt_one.trans_le hl
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hp (a) (ha : a ∈ Icc N (2*N)) : 0 ≤ v a := by
    rcases he a ha with e|e <;> rw [e]
    positivity
  refine ⟨fun a => Z⁻¹ * v a,fun a ha => mul_nonneg (by positivity) (hp a ha),
    ?_,?_,?_,?_⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ hz.ne'
  · intro a ha
    have hv' : v a ≤ (Real.log N ^ (H.card+1)) ^ 2 * ∏ b ∈ H, tau (a+b)^2 := by
      rw [prod_pow,← mul_pow]
      rcases he a ha with e|e
      · exact e.le.trans (sq_nonneg _)
      rw [e,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (expansion_bound H s V a _ hL.le hcard hv) 2
    have hi : Z⁻¹ ≤ Real.log N ^ d / N := by
      apply (inv_le_comm₀ hz (by positivity)).mpr
      rw [inv_div]
      exact hZ
    exact (mul_le_mul hi hv' (hp a ha) (by positivity)).trans
      (le_of_eq (by rw [pow_add _ d,pow_mul]; ring))
  · intro a ha h
    exact hr a ha (lt_of_le_of_ne (hp a ha) (fun e => by simp [← e] at h))
  · intro K hk
    constructor
    · intro b hb
      simp only [← mul_ite_zero, ← mul_sum]
      exact (le_inv_mul_iff₀ hz).mpr ((hm K hk).1 b hb)
    · intro b hb j hj hbj
      simp only [← mul_ite_zero, ← mul_sum]
      exact (inv_mul_le_iff₀ hz).mpr ((hm K hk).2 b hb j hj hbj)

theorem l1_of_raw (h : RawSieve) : L1Sieve := from_point (point_of_raw h)

end Erdos432.Lower

end

/-! ## Order -/

section

/-! An integer sieve cutoff just below the square-root scale.
The logarithmic margin absorbs both the balancing constant and rounding. -/

namespace Erdos432.Large
open Filter

private theorem scale_upper {X L b q : ℝ} (m : ℕ) (hb : 0 ≤ b)
    (hl : 2*(40000000*4^6) ≤ L)
    (hbal : X ≤ (1600000000000000*4^12:ℝ)*b^2*L^(2*m+12))
    (hq : q*L^(m+9) ≤ Real.sqrt X) :
    2*q*L ≤ b := by
  have hl₁ : 1 ≤ L := by linarith
  have hl₀ : 0 < L := zero_lt_one.trans_le hl₁
  have hs : Real.sqrt X ≤ (40000000*4^6)*b*L^(m+6) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact hbal.trans_eq (by ring)
  have h2 : 2*(40000000*4^6) ≤ L^2 := hl.trans (by nlinarith)
  apply le_of_mul_le_mul_right _ (pow_pos hl₀ (m+9))
  calc
    2*q*L*L^(m+9) = 2*L*(q*L^(m+9)) := by ring
    _ ≤ 2*L*((40000000*4^6)*b*L^(m+6)) :=
      mul_le_mul_of_nonneg_left (hq.trans hs) (by positivity)
    _ = 2*(40000000*4^6)*(b*L^(m+7)) := by ring
    _ ≤ L^2*(b*L^(m+7)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = b*L^(m+9) := by ring

theorem choose_scale {A B : Set ℕ} (v : Valid A B) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, gauge m X ≤ Sift.side A X * Sift.side B X →
      ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ X ∧
        (X:ℝ) ≤ (Q:ℝ)^2 * (Real.log X)^(2*(m+10)) ∧
        2 * (Q:ℝ) * Real.log X ≤ min (Sift.side A X) (Sift.side B X) ∧
        (X:ℝ)^(0.4999999:ℝ) ≤ Q := by
  filter_upwards [force_balance v m, eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (2*(40000000*4^6)), power_small (m+9) 0.0000001 (by norm_num) 2]
    with X hbal hx hl hs hp
  let L := Real.log X
  change 2*(40000000*4^6) ≤ L at hl
  have hl₂ : 2 ≤ L := by linarith
  have hl₁ : 1 ≤ L := by linarith
  have hl₀ : 0 < L := zero_lt_one.trans_le hl₁
  have hx₁ : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hx₀ : 0 < (X:ℝ) := zero_lt_one.trans_le hx₁
  let Y := Real.sqrt X / L^(m+9)
  let Q := ⌊Y⌋₊
  have hy : 2*(X:ℝ)^(0.4999999:ℝ) ≤ Y := by
    apply (le_div_iff₀ (pow_pos hl₀ _)).mpr
    calc
      _ = (X:ℝ)^(0.4999999:ℝ) * (2*L^(m+9)) := by ring
      _ ≤ (X:ℝ)^(0.4999999:ℝ) * (X:ℝ)^(0.0000001:ℝ) :=
        mul_le_mul_of_nonneg_left hs.le (by positivity)
      _ = Real.sqrt X := by
        rw [← Real.rpow_add hx₀, Real.sqrt_eq_rpow]
        norm_num
  have hpow : 1 ≤ (X:ℝ)^(0.4999999:ℝ) := Real.one_le_rpow hx₁ (by norm_num)
  have hf : Y < (Q:ℝ)+1 := Nat.lt_floor_add_one Y
  have hq : (X:ℝ)^(0.4999999:ℝ) ≤ Q := by linarith
  have hq₁ : 1 ≤ (Q:ℝ) := hpow.trans hq
  have hqy : (Q:ℝ) ≤ Y := Nat.floor_le (by linarith)
  refine ⟨Q, by exact_mod_cast hq₁, ?_, ?_, ?_, hq⟩
  · apply Nat.floor_le_of_le
    exact (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hl₁)).trans
      (Real.sqrt_le_iff.mpr ⟨hx₀.le, by nlinarith⟩)
  · have hyl : Y ≤ Q*L := by nlinarith
    have hrl : Real.sqrt X ≤ Q*L^(m+10) := calc
      _ ≤ Q*L*L^(m+9) := (div_le_iff₀ (pow_pos hl₀ _)).mp hyl
      _ = _ := by ring
    calc
      (X:ℝ) = (Real.sqrt X)^2 := (Real.sq_sqrt hx₀.le).symm
      _ ≤ ((Q:ℝ)*L^(m+10))^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrl _
      _ = (Q:ℝ)^2 * L^(2*(m+10)) := by ring
  · exact scale_upper m (le_min (Sift.side_nonneg A X) (Sift.side_nonneg B X))
      hl (hbal hp).2 ((le_div_iff₀ (pow_pos hl₀ _)).mp hqy)

end Erdos432.Large

end

/-! ## Uniform -/

section

/-! The prime sum of the occupancy error and both squared ℓ¹ distances.
The empirical distributions of the two subpopulations may overlap. -/
namespace Erdos432.Leak
open Finset Real

/-- Occupancy error and squared ℓ¹ deviations from the uniform probabilities
on the complementary classes determined by the full set D. -/
noncomputable def deviation (E F D : Finset ℕ) (p : ℕ) : ℝ :=
  if hp : 0 < p then
    letI : NeZero p := ⟨hp.ne'⟩
    let S := (D.image fun x : ℕ => - (x : ZMod p))ᶜ
    ((S.card:ℝ)/p - 1/2)^2 +
    (∑ z, |(freq E (fun x => (x : ZMod p)) z : ℝ)/E.card -
      (if z ∈ S then 1/(S.card:ℝ) else 0)|)^2 +
    (∑ z, |(freq F (fun x => - (x : ZMod p)) z : ℝ)/F.card -
      (if z ∈ Sᶜ then 1/(Sᶜ.card:ℝ) else 0)|)^2
  else 0

theorem deviation_nonneg (E F D : Finset ℕ) (p : ℕ) : 0 ≤ deviation E F D p := by
  unfold deviation
  split
  · dsimp only
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  · exact le_rfl

private theorem sign_test {γ : Type*} [Fintype γ] [DecidableEq γ]
    (E : Finset ℕ) (f : ℕ → γ) (S : Finset γ) (p : ℕ)
    (he : E.Nonempty) (hp : Fintype.card γ = p) :
    (∑ z, |(freq E f z : ℝ)/E.card - (if z ∈ S then 1/(S.card:ℝ) else 0)|)^2 ≤
      4 * (p:ℝ) * gapSq E f S p := by
  let d := fun z => (freq E f z : ℝ)/E.card - (if z ∈ S then 1/(S.card:ℝ) else 0)
  let g := fun z => if 0 ≤ d z then (1:ℝ) else -1
  have hg (z) : |g z| ≤ 1 := by unfold g; split <;> simp
  have hs (z) : |d z| = d z * g z := by
    unfold g
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hu : (∑ z, |d z|) = testError E f S g := by
    rw [sum_congr rfl (fun z _ => hs z)]
    simp only [d,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_mem,univ_inter,
      ← mul_sum,testError]
    rw [one_div,div_eq_mul_inv (∑ z ∈ S, g z),mul_comm (S.card:ℝ)⁻¹]
  rw [show (∑ z, |(freq E f z : ℝ)/E.card -
        (if z ∈ S then 1/(S.card:ℝ) else 0)|) = testError E f S g from hu]
  exact testError_sq E f S p g he hp hg

theorem deviation_le {E F D : Finset ℕ} {p : ℕ} (he : E.Nonempty)
    (hf : F.Nonempty) (hp : p.Prime) :
    deviation E F D p ≤ 5 * (p:ℝ) * discrepancy E F D p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let S := (D.image fun x : ℕ => - (x : ZMod p))ᶜ
  let f := fun x : ℕ => (x : ZMod p)
  let g := fun x : ℕ => - (x : ZMod p)
  have hl := sign_test E f S p he (ZMod.card _)
  have hr := sign_test F g Sᶜ p hf (ZMod.card _)
  have ho : (1 - 2 * (S.card : ℝ) / p)^2 ≤
      (p:ℝ) * gapSq E f S p := bias_one E f S p (ZMod.card _) he hp.pos
  have hn : 0 ≤ (p:ℝ) * gapSq F g Sᶜ p :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))
  have hm : 0 ≤ (p:ℝ) * gapSq E f S p := (sq_nonneg _).trans ho
  rw [deviation, dif_pos hp.pos,discrepancy,dif_pos hp.pos]
  dsimp only
  rw [show (1 - 2 * (S.card : ℝ) / p)^2 = 4 * ((S.card:ℝ)/p-1/2)^2 by ring] at ho
  dsimp only [S,f,g] at hl hr ho hn hm
  linarith only [hl,hr,ho,hn,hm]


/-- Uniformity for all sufficiently large subsets of the truncations, with no
disjointness assumption. The reference classes depend on the full cut of B. -/
theorem uniform_truncated {A B : Set ℕ} (v : Valid A B)
    {X Q b : ℕ} (hX : 1 < X) (hQ : 1 ≤ Q) (hq : Q ≤ X)
    (hscale : (X:ℝ) ≤ (Q:ℝ)^2 * (log X)^(2*b))
    {E F : Finset ℕ} (he : E ⊆ Truncation.cut A X) (hf : F ⊆ Truncation.cut B X)
    (heq : (Q:ℝ) * log X ≤ E.card) (hfq : (Q:ℝ) * log X ≤ F.card) :
    (∑ p ∈ small Q, (log p/p) * deviation E F (Truncation.cut B X) p) ≤
      100*(b:ℝ)*log (log X)+500 := by
  have hq' : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hl : 0 < log X := Real.log_pos (by exact_mod_cast hX)
  have he' := card_pos.mp (Nat.cast_pos.mp ((mul_pos hq' hl).trans_le heq))
  have hf' := card_pos.mp (Nat.cast_pos.mp ((mul_pos hq' hl).trans_le hfq))
  let D := Truncation.cut B X
  have hs : (∑ p ∈ small Q, (log p/p) * deviation E F D p) ≤
      5 * ∑ p ∈ small Q, discrepancy E F D p * log p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpr := (mem_small.mp hp).1
    have hn : 0 ≤ log p / p := div_nonneg (Real.log_nonneg
      (by exact_mod_cast hpr.pos)) (Nat.cast_nonneg _)
    have ht := deviation_le (D := D) he' hf' hpr
    refine (mul_le_mul_of_nonneg_left ht hn).trans ?_
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
    exact le_of_eq (by field_simp; ring)
  have hn : 0 ≤ ∑ p ∈ small Q, (log p/p) * deviation E F D p := by
    apply sum_nonneg
    intro p hp
    have hp' := (mem_small.mp hp).1.pos
    exact mul_nonneg (div_nonneg (Real.log_nonneg
      (by exact_mod_cast hp')) (Nat.cast_nonneg _)) (deviation_nonneg _ _ _ _)
  unfold D at hs hn
  linarith only [hn,hs,discrepancy_truncated v hX hQ hq hscale he hf heq hfq]

end Erdos432.Leak

end

/-! ## Trim -/

section

/-! Cleaning at a large-product cutoff and Fourier estimates on arbitrary subsets. -/
namespace Erdos432.Large
open Finset Filter Truncation
open scoped Pointwise

theorem energy_of_subset {A B : Set ℕ} (v : Valid A B) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, gauge m X ≤ Sift.side A X * Sift.side B X →
      ∀ E : Finset ℕ, E ⊆ cut A X →
      (additiveEnergy E:ℝ) ≤ (E.card:ℝ)^2 * (X:ℝ)^(0.4999999:ℝ) := by
  filter_upwards [power_balance v m 0.0000001 (by norm_num), energy_saving]
    with X hbal hen h E he
  have hb : (X:ℝ)^(0.4999999:ℝ) ≤ Sift.side B X := by
    rw [show (0.4999999:ℝ) = 1/2-0.0000001 by norm_num]
    exact (hbal h).1.le.trans (min_le_right _ _)
  apply hen E (cut B X) hb (fun a ha => (mem_cut.mp (he ha)).2)
    (fun b hb' => (mem_cut.mp hb').2)
  apply v.2.2.mono
  intro s hs
  obtain ⟨a,ha,b,hb',rfl⟩ := Set.mem_add.mp hs
  exact Set.mem_add.mpr ⟨a,(mem_cut.mp (he ha)).1,b,(mem_cut.mp hb').1,rfl⟩

theorem trimmed {A B : Set ℕ} (v : Valid A B) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, gauge m X ≤ Sift.side A X * Sift.side B X →
      ∀ Y : ℕ, 2*Y^2 ≤ (cut A X).card →
      ∃ E : Finset ℕ, E ⊆ cut A X ∧ (cut A X).card ≤ 2*E.card ∧
        (∀ a ∈ E, ∀ b ∈ B, ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ a+b) ∧
        (additiveEnergy E:ℝ) ≤ (E.card:ℝ)^2 * (X:ℝ)^(0.4999999:ℝ) := by
  filter_upwards [energy_of_subset v m] with X hen h Y hy
  have hsub : (cut A X : Set ℕ) ⊆ A := fun _ ha => (mem_cut.mp ha).1
  obtain ⟨E,he,hs,ha⟩ := Leak.cleaning v.2.2 hsub Y
  exact ⟨E,he,by omega,ha,hen h E he⟩

theorem fourth_saving : ∀ᶠ X : ℕ in atTop, ∀ (A B : Finset ℕ),
    (X:ℝ)^(0.4999999:ℝ) ≤ B.card → (∀ a ∈ A, a ≤ X) → (∀ b ∈ B, b ≤ X) →
    ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime →
    ∀ T : ℕ, (∑ z ∈ farey T, ‖wave A ((z.2:ℝ)/z.1)‖^4) ≤
      32 * max (2*(X:ℝ)) ((T:ℝ)^2) * ((A.card:ℝ)^2 * (X:ℝ)^(0.4999999:ℝ)) := by
  filter_upwards [energy_saving] with X he A B hb hA hB h T
  exact (fourth_moment X T A hA).trans
    (mul_le_mul_of_nonneg_left (he A B hb hA hB h) (by positivity))

theorem truncation_saving : ∀ᶠ X : ℕ in atTop, ∀ (A B : Finset ℕ),
    (X:ℝ)^(0.4999999:ℝ) ≤ B.card → (∀ a ∈ A, a ≤ X) → (∀ b ∈ B, b ≤ X) →
    ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime →
    ∀ (T : ℕ) (D : Finset (ℕ × ℕ)), D ⊆ farey T →
    ∀ (c : ℕ × ℕ → ℂ) (ν : ℕ → ℝ) (M : ℝ),
    (∀ q ∈ Icc 1 T, 0 ≤ ν q ∧ ν q ≤ M) →
    (∑ q ∈ Icc 1 T, ν q ≤ 1) →
    (∀ q ∈ Icc 1 T, ∑ z ∈ D.filter (fun z => z.1 = q), ‖c z‖^2 ≤ 4) →
    (∑ z ∈ D, ν z.1 * ‖c z‖ * ‖wave A ((z.2:ℝ)/z.1)‖)^4 ≤
      512 * M^2 * D.card * max (2*(X:ℝ)) ((T:ℝ)^2) *
        ((A.card:ℝ)^2 * (X:ℝ)^(0.4999999:ℝ)) := by
  filter_upwards [energy_saving] with X he A B hb hA hB h T D hD c ν M hν hν' hc
  exact (truncation_bound X T A hA D hD c ν M hν hν' hc).trans
    (mul_le_mul_of_nonneg_left (he A B hb hA hB h) (by positivity))

end Erdos432.Large

end

/-! ## TrimDecay -/

section

/-! Quantitative decay of a discarded Fourier sum after normalization. -/
namespace Erdos432.Large
open Finset Filter
open scoped Pointwise

private theorem trim_power_bound {x a d : ℝ} (hx : 0 < x)
    (ha : x^(0.49999999:ℝ) ≤ a) (hd : d ≤ x^(-0.49999996:ℝ)) :
    512*d*(2*x)*(a^2*x^(0.4999999:ℝ)) ≤ (6*x^(-0.00000001:ℝ)*a)^4 := by
  have ha' : 0 < a := (Real.rpow_pos_of_pos hx _).trans_le ha
  have hpow : x^(-0.49999996:ℝ)*x*x^(0.4999999:ℝ) =
      (x^(-0.00000001:ℝ))^4*(x^(0.49999999:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add_one hx.ne', ← Real.rpow_add hx]
    norm_num
  calc
    _ ≤ 512*x^(-0.49999996:ℝ)*(2*x)*(a^2*x^(0.4999999:ℝ)) := by gcongr
    _ = 1024*a^2*(x^(-0.49999996:ℝ)*x*x^(0.4999999:ℝ)) := by ring
    _ = 1024*a^2*((x^(-0.00000001:ℝ))^4*(x^(0.49999999:ℝ))^2) := by rw [hpow]
    _ ≤ 1296*a^2*((x^(-0.00000001:ℝ))^4*a^2) := by gcongr; norm_num
    _ = _ := by ring

/-- Each denominator has squared coefficient mass at most four. If the
effective total weight M² |D| is small, the normalized loss tends to zero. -/
theorem truncation_decay : ∀ᶠ X : ℕ in atTop, ∀ (A B : Finset ℕ),
    (X:ℝ)^(0.49999999:ℝ) ≤ A.card → (X:ℝ)^(0.4999999:ℝ) ≤ B.card →
    (∀ a ∈ A, a ≤ X) → (∀ b ∈ B, b ≤ X) →
    ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime →
    ∀ (T : ℕ) (D : Finset (ℕ × ℕ)), T^2 ≤ 2*X → D ⊆ farey T →
    ∀ (c : ℕ × ℕ → ℂ) (ν : ℕ → ℝ) (M : ℝ),
    (∀ q ∈ Icc 1 T, 0 ≤ ν q ∧ ν q ≤ M) →
    (∑ q ∈ Icc 1 T, ν q ≤ 1) →
    (∀ q ∈ Icc 1 T, ∑ z ∈ D.filter (fun z => z.1 = q), ‖c z‖^2 ≤ 4) →
    M^2 * D.card ≤ (X:ℝ)^(-0.49999996:ℝ) →
    (∑ z ∈ D, ν z.1 * ‖c z‖ * ‖wave A ((z.2:ℝ)/z.1)‖) / A.card ≤
      6 * (X:ℝ)^(-0.00000001:ℝ) := by
  filter_upwards [truncation_saving,eventually_ge_atTop 1]
    with X he hx A B ha hb hA hB h T D ht hD c ν M hν hν' hc hd
  have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have ha' : 0 < (A.card:ℝ) := (Real.rpow_pos_of_pos hx' _).trans_le ha
  have hsave := he A B hb hA hB h T D hD c ν M hν hν' hc
  have ht' : (T:ℝ)^2 ≤ 2*(X:ℝ) := by exact_mod_cast ht
  rw [max_eq_left ht',mul_assoc 512 (M^2)] at hsave
  rw [div_le_iff₀ ha']
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    (hsave.trans (trim_power_bound hx' ha hd))

end Erdos432.Large

end

/-! ## Input -/

section

namespace Erdos432.Large
open Finset Filter Truncation Sift
open scoped Pointwise

/-- A large population with no small-prime collisions, a power saving in
energy, and uniform comparison bounds for all sufficiently large subsets. -/
def FrontSet (A B : Set ℕ) (m X Q : ℕ) : Prop :=
  ∃ E : Finset ℕ, E ⊆ cut A X ∧ (cut A X).card ≤ 2*E.card ∧
    (Q:ℝ)*Real.log X ≤ E.card ∧
    (∀ a ∈ E, ∀ b ∈ B, ∀ p : ℕ, p.Prime → p ≤ Q.sqrt → ¬ p ∣ a+b) ∧
    (∀ D : Finset ℕ, D ⊆ E →
      (additiveEnergy D:ℝ) ≤ (D.card:ℝ)^2 * (X:ℝ)^(0.4999999:ℝ)) ∧
    (∀ D F : Finset ℕ, D ⊆ E → F ⊆ cut B X → (Q:ℝ)*Real.log X ≤ D.card →
      (Q:ℝ)*Real.log X ≤ F.card →
      (∑ p ∈ Leak.small Q, (Real.log p/p) * Leak.deviation D F (cut B X) p) ≤
      100*((m+10:ℕ):ℝ)*Real.log (Real.log X)+500)

private theorem get_front {A B : Set ℕ} (v : Valid A B) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, gauge m X ≤ side A X * side B X →
    ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (X:ℝ) ≤ (Q:ℝ)^2 * (Real.log X)^(2*(m+10)) →
    2*(Q:ℝ)*Real.log X ≤ side A X → FrontSet A B m X Q := by
  have hlog : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log X :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlog, eventually_ge_atTop 2, energy_of_subset v m, trimmed v m]
    with X hl hx hen ht hp Q hQ hq hscale ha
  unfold side at ha
  have hsq : Q.sqrt^2 ≤ Q := Nat.le_sqrt'.mp le_rfl
  have hy : 2*Q.sqrt^2 ≤ (cut A X).card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    calc
      _ ≤ 2*(Q:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hsq
      _ ≤ 2*(Q:ℝ)*Real.log X := le_mul_of_one_le_right (by positivity) hl
      _ ≤ _ := ha
  obtain ⟨E,he,hs,hsmall,_⟩ := ht hp _ hy
  refine ⟨E,he,hs,?_,hsmall,fun D hd => hen hp D (hd.trans he),?_⟩
  · have : ((cut A X).card:ℝ) ≤ 2*(E.card:ℝ) := by exact_mod_cast hs
    linarith
  exact fun D F hd hf hd' hf' => Leak.uniform_truncated v hx hQ hq hscale
    (hd.trans he) hf hd' hf'

theorem swap_valid {A B : Set ℕ} (v : Valid A B) : Valid B A := by
  refine ⟨v.2.1,v.1,?_⟩
  rw [add_comm]
  exact v.2.2

def Ready (A B : Set ℕ) (m X : ℕ) : Prop :=
  balanced A B m X ∧
  ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ X ∧
    (X:ℝ) ≤ (Q:ℝ)^2 * (Real.log X)^(2*(m+10)) ∧
    (X:ℝ)^(0.4999999:ℝ) ≤ Q ∧
    FrontSet A B m X Q ∧ FrontSet B A m X Q

theorem front {A B : Set ℕ} (v : Valid A B) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, gauge m X ≤ side A X * side B X → Ready A B m X := by
  filter_upwards [force_balance v m, choose_scale v m, get_front v m,
    get_front (swap_valid v) m] with X h hs ha hb hp
  obtain ⟨Q,hQ,hq,hscale,hm,hl⟩ := hs hp
  obtain ⟨hlA,hlB⟩ := le_min_iff.mp hm
  refine ⟨h hp,Q,hQ,hq,hscale,hl,ha hp Q hQ hq hscale hlA,?_⟩
  rw [mul_comm] at hp
  exact hb hp Q hQ hq hscale hlB

end Erdos432.Large

end

/-! ## Failure -/

section

set_option exponentiation.threshold 512
namespace Erdos432.Large
open Filter Sift Asymptotics Split

private theorem bracket (X : ℕ) : ∃ k : ℕ, (k-1)^396 ≤ X ∧ X < k^396 := by
  have h : ∃ k : ℕ, X < k^396 := by
    refine ⟨X+1,lt_of_lt_of_le (Nat.lt_succ_self X) ?_⟩
    simpa using Nat.pow_le_pow_right (by omega : 0 < X+1) (show 1 ≤ 396 by decide)
  let k := Nat.find h
  have hk : X < k^396 := Nat.find_spec h
  have hp : 0 < k := by
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn,zero_pow (by decide : 396 ≠ 0)] at hk
    omega
  exact ⟨k,le_of_not_gt (Nat.find_min h (show k-1 < k by omega)),hk⟩

/-- If the proposed upper bound fails, the very same side is quadratically
sparse at arbitrarily large high-density cutoffs satisfying all the
distribution and energy estimates. The integer k brackets the cutoff by consecutive powers. -/
def Escape (A B S : Set ℕ) (m X : ℕ) : Prop :=
  gauge (m+1) X ≤ growth A B X ∧ Ready A B (m+1) X ∧
  ∃ k : ℕ, 1000000 ≤ k ∧ (k-1)^396 ≤ X ∧ X < k^396 ∧ SparseQuadratics (k^4) k S

theorem obstruction {A B : Set ℕ} (v : Valid A B) {m : ℕ}
    (h : ¬ growth A B =o[atTop] gauge m) :
    ∃ S : Set ℕ, (S = A ∨ S = B) ∧ ∃ᶠ X : ℕ in atTop, Escape A B S m X := by
  obtain ⟨s,hs,hu,_,_⟩ := two_large_diagonal v h
  have hh : ∃ᶠ X : ℕ in atTop, Escape A B A m X ∨ Escape A B B m X := by
    apply frequently_atTop.mpr
    intro a
    obtain ⟨i,hi,hi',hi''⟩ := (hs.tendsto_atTop.eventually
      ((eventually_ge_atTop a).and ((eventually_ge_atTop (1000000^396)).and
        (front v (m+1))))).exists
    have hr := hi'' ((hu i).trans (Truncation.growth_le_product A B (s i)))
    obtain ⟨k,hk,hk'⟩ := bracket (s i)
    have hk₀ : 1000000 ≤ k := by
      by_contra! hsmall
      exact (not_le_of_gt hk') ((Nat.pow_le_pow_left hsmall.le 396).trans hi')
    refine ⟨s i,hi,?_⟩
    have hk₁ : 1000000 ≤ k^4 :=
      hk₀.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < k) (show 1 ≤ 4 by decide))
    rcases sparse_quadratics_side (k^4) k hk₁ le_rfl A B v.2.2 with ha|hb
    · exact Or.inl ⟨hu i,hr,k,hk₀,hk,hk',ha⟩
    exact Or.inr ⟨hu i,hr,k,hk₀,hk,hk',hb⟩
  rcases frequently_or_distrib.mp hh with ha|hb
  · exact ⟨A,Or.inl rfl,ha⟩
  exact ⟨B,Or.inr rfl,hb⟩

end Erdos432.Large

end

/-! ## Fourier -/

section

namespace Erdos432.Fourier
open Finset
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p]

noncomputable def ft (g : ZMod p → ℂ) (j : ZMod p) := ∑ a, g a * ZMod.stdAddChar (-(j*a))

private theorem star_kernel (x : ZMod p) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [Complex.star_def, AddChar.map_neg_eq_conj]

private theorem corr_inner (f : ZMod p → ℂ) (t x y : ZMod p) :
    (∑ a, (f x * ZMod.stdAddChar (-(a*x))) *
      star (f y * ZMod.stdAddChar (-((a-t)*y)))) =
    if x = y then (p:ℂ)*(f x * star (f x) * ZMod.stdAddChar (-(t*x))) else 0 := by
  have hi (a : ZMod p) :
      (f x * ZMod.stdAddChar (-(a*x))) * star (f y * ZMod.stdAddChar (-((a-t)*y))) =
      ZMod.stdAddChar (a*(y-x)) * (f x * star (f y) * ZMod.stdAddChar (-(t*y))) := by
    rw [star_mul, star_kernel, neg_neg]
    calc
      _ = ZMod.stdAddChar (-(a*x) + (a-t)*y) * (f x * star (f y)) := by
        rw [AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        rw [show -(a*x) + (a-t)*y = a*(y-x) + -(t*y) by ring, AddChar.map_add_eq_mul]
        ring
  simp only [hi, ← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    sub_eq_zero, ZMod.card]
  by_cases he : x = y
  · simp [he]
  · simp [he,Ne.symm he]

theorem corr_ft (f : ZMod p → ℂ) (t : ZMod p) :
    ∑ a, ft f a * star (ft f (a-t)) =
      (p:ℂ) * ft (fun z => f z * star (f z)) t := by
  simp only [ft, star_sum, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [corr_inner, Fintype.sum_ite_eq]

theorem parseval (g : ZMod p → ℂ) :
    ∑ j, ‖ft g j‖^2 = (p:ℝ) * ∑ a, ‖g a‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  have h := corr_ft g 0
  rw [show ft (fun z => g z * star (g z)) 0 = ∑ z, g z * star (g z) by simp [ft]] at h
  simpa only [sub_zero, Complex.star_def, Complex.mul_conj,Complex.normSq_eq_norm_sq] using h

theorem ft_corr (g : ZMod p → ℂ) (j : ZMod p) :
    ft (fun t => ∑ a, g a * star (g (a-t))) j = ft g j * star (ft g j) := by
  simp only [ft, star_sum, sum_mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, ← Equiv.sum_comp (Equiv.subLeft a) (fun b : ZMod p =>
    (g a * ZMod.stdAddChar (-(j*a))) * star (g b * ZMod.stdAddChar (-(j*b))))]
  apply sum_congr rfl
  intro t _
  change _ = (g a * ZMod.stdAddChar (-(j*a))) *
    star (g (a-t) * ZMod.stdAddChar (-(j*(a-t))))
  rw [star_mul, star_kernel, neg_neg, show -(j*t) = -(j*a) + j*(a-t) by ring,
    AddChar.map_add_eq_mul]
  ring

theorem correlation_bound (g : ZMod p → ℂ) (B : ℝ) (h : ∀ j, ‖ft g j‖ ≤ B) :
    ∑ t : ZMod p, ‖∑ a, g a * star (g (a-t))‖^2 ≤ B^2 * ∑ a, ‖g a‖^2 := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine le_of_mul_le_mul_left ?_ hp
  rw [← parseval (fun t => ∑ a, g a * star (g (a-t))),mul_left_comm (p:ℝ),← parseval g,
    mul_sum]
  apply sum_le_sum
  intro j _
  rw [ft_corr,norm_mul,norm_star,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h j) _) (sq_nonneg _)

end Erdos432.Fourier

end

/-! ## Half -/

section

/-! Exact half-size residue tests and their basic norms. -/
namespace Erdos432.Fourier
open Finset

variable {p : ℕ} [Fact p.Prime]

noncomputable def half (R : Finset (ZMod p)) (z : ZMod p) : ℂ :=
  ((p:ℂ)*(if z ∈ R then 1 else 0)-R.card)/((p:ℂ)-R.card)

theorem half_sum (R : Finset (ZMod p)) : ∑ z, half R z = 0 := by
  simp only [half,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum]
  simp [← sum_filter,ZMod.card]

omit [Fact p.Prime] in
private theorem real_params (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1) :
    1 ≤ (p:ℝ)-R.card ∧ (R.card:ℝ) = ((p:ℝ)-R.card)+1 := by
  have h : 2*(R.card:ℝ) = (p:ℝ)+1 := by exact_mod_cast hR
  have h' : (3:ℝ) ≤ p := by exact_mod_cast hp
  constructor <;> linarith

omit [Fact p.Prime] in
private theorem half_in (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    {z : ZMod p} (hz : z ∈ R) : half R z = 1 := by
  have hr : R.card < p := by omega
  have h' : (p:ℂ) ≠ R.card := by exact_mod_cast hr.ne'
  rw [half, if_pos hz,mul_one,div_self (sub_ne_zero.mpr h')]

omit [Fact p.Prime] in
private theorem half_out (R : Finset (ZMod p))
    {z : ZMod p} (hz : z ∉ R) : half R z = ((-(R.card:ℝ) / ((p:ℝ)-R.card) : ℝ) : ℂ) := by
  simp [half,hz]

omit [Fact p.Prime] in
theorem half_norm (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    (z : ZMod p) : ‖half R z‖ ≤ 2 := by
  by_cases hz : z ∈ R
  · rw [half_in R hp hR hz,norm_one]
    norm_num
  obtain ⟨h,h'⟩ := real_params R hp hR
  rw [half_out R hz,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by linarith),div_le_iff₀ (by linarith)]
  linarith

theorem half_error (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1) :
    ∑ z, ‖half R z * star (half R z) - 1‖ ≤ 8 := by
  let a : ℝ := (p:ℝ)-R.card
  obtain ⟨h,h'⟩ := real_params R hp hR
  have ha : 1 ≤ a := h
  have hb : 0 < a := zero_lt_one.trans_le ha
  have hc : (Rᶜ.card : ℝ) = a := by
    rw [card_compl,Nat.cast_sub (card_le_univ _),ZMod.card]
  rw [← sum_add_sum_compl R, sum_eq_zero (s := R) (fun z hz => by simp [half_in R hp hR hz]),
    zero_add]
  calc
    _ = ∑ _z ∈ Rᶜ, |((a+1)/a)^2 - 1| := by
      refine sum_congr rfl fun z hz => ?_
      rw [half_out R (mem_compl.mp hz)]
      change ‖((-(R.card:ℝ) / a : ℝ) : ℂ) * star (((-(R.card:ℝ) / a : ℝ) : ℂ)) - 1‖ = _
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h']
      change |(-(a+1)/a)*(-(a+1)/a)-1| = _
      rw [neg_div, neg_mul_neg, sq]
    _ = |2 + 1/a| := by
      rw [sum_const,nsmul_eq_mul,hc,← abs_of_pos hb,← abs_mul,abs_of_pos hb]
      congr 1
      field_simp
      ring
    _ ≤ 8 := by
      rw [abs_of_pos (by positivity)]
      have hh := (div_le_iff₀ hb).mpr (show 1 ≤ 1*a by linarith)
      linarith

theorem half_correlation (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    (chi : ZMod p → ℂ) (hchi : ∑ z, chi z = 0) (δ : ℝ)
    (h : ‖∑ z ∈ R, chi z‖ ≤ R.card*δ) :
    ‖∑ z, half R z * chi z‖ ≤ 2 * (p:ℝ)*δ := by
  have he : ∑ z, half R z * chi z =
      (p:ℂ) * (∑ z ∈ R, chi z) / ((p:ℂ)-R.card) := by
    simp only [half, div_mul_eq_mul_div,div_eq_mul_inv]
    simp only [← mul_assoc, mul_right_comm _ ((p:ℂ)-R.card)⁻¹, ← sum_mul,
      sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hchi, mul_zero, sub_zero,
      ite_mul, one_mul, zero_mul, ← sum_filter]
    simp
    exact Or.inl (mul_comm _ _)
  obtain ⟨ha,hb⟩ := real_params R hp hR
  have hp' : 0 < (p:ℝ)-R.card := by linarith
  have hd : 0 ≤ δ := by
    have hr : 0 < (R.card:ℝ) := by linarith
    exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) hr
  rw [he,norm_div,norm_mul,Complex.norm_natCast,
    show (p:ℂ)-R.card = (((p:ℝ)-R.card:ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp',div_le_iff₀ hp']
  have hu : (R.card:ℝ) ≤ 2*((p:ℝ)-R.card) := by linarith
  calc
    _ ≤ (p:ℝ) * (R.card*δ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (p:ℝ) * ((2*((p:ℝ)-R.card))*δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hd) (by positivity)
    _ = _ := by ring

end Erdos432.Fourier

end

/-! ## Gauss -/

section

/-! The Legendre twist of a finite Fourier transform. All transforms in this
section are unnormalized. -/
namespace Erdos432.Fourier
open Finset

variable {p : ℕ} [Fact p.Prime]

noncomputable def chi (a : ZMod p) : ℂ := quadraticChar (ZMod p) a

theorem chi_zero (p : ℕ) [Fact p.Prime] : chi (0 : ZMod p) = 0 := by
  simp [chi]

theorem star_chi (a : ZMod p) : star (chi a) = chi a := star_intCast _

theorem norm_chi_eq_one {a : ZMod p} (ha : a ≠ 0) : ‖chi a‖ = 1 := by
  rcases quadraticChar_dichotomy ha with h|h <;> simp [chi,h]

theorem norm_chi_le (a : ZMod p) : ‖chi a‖ ≤ 1 := by
  by_cases h : a = 0
  · simp [h,chi_zero]
  exact (norm_chi_eq_one h).le

private theorem odd_char (hp : 2 < p) : ringChar (ZMod p) ≠ 2 :=
  ne_of_eq_of_ne (ZMod.ringChar_zmod_n p) hp.ne'

theorem sum_chi (hp : 2 < p) : ∑ z : ZMod p, chi z = 0 := by
  simp only [chi, ← Int.cast_sum, quadraticChar_sum_zero (odd_char hp), Int.cast_zero]

private noncomputable def quadratic (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (algebraMap ℤ ℂ)

private theorem quadratic_ne_one (hp : 2 < p) : quadratic p ≠ 1 := by
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' (odd_char hp)
  refine MulChar.ne_one_iff.mpr ⟨a,?_⟩
  rw [quadratic, MulChar.ringHomComp_apply,ha,map_neg,map_one]
  norm_num

private theorem gauss_norm (hp : 2 < p) :
    ‖gaussSum (quadratic p) ZMod.stdAddChar‖ = Real.sqrt p := by
  have h := gaussSum_sq (quadratic_ne_one hp)
    ((quadraticChar_isQuadratic (ZMod p)).comp _) (ZMod.isPrimitive_stdAddChar p)
  change gaussSum (quadratic p) ZMod.stdAddChar ^ 2 = quadratic p (-1) * Fintype.card (ZMod p) at h
  have hh := congrArg (fun z : ℂ => ‖z‖) h
  have hn : ‖quadratic p (-1)‖ = 1 := norm_chi_eq_one (neg_ne_zero.mpr one_ne_zero)
  simp only [norm_pow,norm_mul,hn,one_mul,ZMod.card,Complex.norm_natCast] at hh
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hh)

private theorem ft_chi (hp : 2 < p) (x : ZMod p) :
    ft chi x = chi (-1 : ZMod p) * gaussSum (quadratic p) ZMod.stdAddChar * chi x := by
  by_cases hx : x = 0
  · subst x
    simp only [ft,zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one,sum_chi hp,chi_zero,mul_zero]
  have hn : chi (-x) = chi (-1 : ZMod p) * chi x := by
    unfold chi
    rw [← Int.cast_mul,← map_mul,neg_one_mul]
  have hs : chi (-x)^2 = 1 := by
    unfold chi
    rw [← Int.cast_pow,quadraticChar_sq_one (neg_ne_zero.mpr hx), Int.cast_one]
  let a := Units.mk0 (-x) (neg_ne_zero.mpr hx)
  have ht : chi (-x) * ft chi x = gaussSum (quadratic p) ZMod.stdAddChar := by
    have h := gaussSum_mulShift (quadratic p) ZMod.stdAddChar a
    simp only [gaussSum, AddChar.mulShift_apply, a, Units.val_mk0, neg_mul] at h
    exact h
  rw [← ht, show chi (-1 : ZMod p) * (chi (-x) * ft chi x) * chi x =
    (chi (-1 : ZMod p) * chi x) * chi (-x) * ft chi x by ring, ← hn, ← sq, hs,one_mul]

/-- A Gauss sum turns the Legendre twist of a Fourier transform back into a
correlation with translated Legendre symbols. The sign of the additive
character contributes only a factor of absolute value one. -/
theorem norm_ft_chi_ft (hp : 2 < p) (f : ZMod p → ℂ) (j : ZMod p) :
    ‖ft (fun a => chi a * ft f a) j‖ = Real.sqrt p * ‖∑ z, f z * chi (z+j)‖ := by
  have h : ft (fun a => chi a * ft f a) j =
      (chi (-1 : ZMod p) * gaussSum (quadratic p) ZMod.stdAddChar) *
        (∑ z, f z * chi (z+j)) := by
    calc
      _ = ∑ z, f z * ft chi (z+j) := by
        simp only [ft,mul_sum,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        apply sum_congr rfl
        intro a _
        rw [show -((z+j)*a) = -(a*z) + -(j*a) by ring,
          AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        rw [ft_chi hp]
        ring
  rw [h, norm_mul, norm_mul, norm_chi_eq_one (neg_ne_zero.mpr one_ne_zero),
    one_mul,gauss_norm hp]

end Erdos432.Fourier

end

/-! ## Coset -/

section

/-! Exact square-coset substitution in a correlation at a nonzero shift. -/
namespace Erdos432.Fourier
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem chi_mul (x y : ZMod p) : chi (x*y) = chi x * chi y := by
  rw [chi, map_mul, Int.cast_mul]
  rfl

theorem chi_sq {x : ZMod p} (hx : x ≠ 0) : chi x ^ 2 = 1 := by
  rw [chi, ← Int.cast_pow,quadraticChar_sq_one hx, Int.cast_one]

private theorem sq_sum (hp : 2 < p) (g : ZMod p → ℂ) :
    (∑ z : ZMod p, g (z^2)) = ∑ y, (chi y + 1) * g y := by
  rw [← sum_fiberwise univ (fun z : ZMod p => z^2) (fun z => g (z^2))]
  apply sum_congr rfl
  intro y _
  have hc : ((univ.filter (fun z : ZMod p => z^2 = y)).card:ℂ) = chi y + 1 := by
    have ho : ringChar (ZMod p) ≠ 2 := ne_of_eq_of_ne (ZMod.ringChar_zmod_n p) hp.ne'
    have hc' := congrArg (fun z : ℤ => (z:ℂ)) (quadraticChar_card_sqrts ho y)
    have he : (univ.filter (fun z : ZMod p => z^2 = y)) =
        {z : ZMod p | z^2 = y}.toFinset := by ext; simp
    rw [he]
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one, chi] using hc'
  calc
    _ = ∑ _z ∈ univ.filter (fun z : ZMod p => z^2 = y), g y := by
      apply sum_congr rfl
      intro z hz
      rw [(mem_filter.mp hz).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]

theorem scaled_sq_sum (hp : 2 < p) (s : ZMod p) (hs : s ≠ 0) (g : ZMod p → ℂ) :
    ∑ z, g (s*z^2) = ∑ y, (chi s * chi y + 1) * g y := by
  rw [sq_sum hp (fun z => g (s*z))]
  refine sum_bij' (fun z _ => s*z) (fun y _ => y/s) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun _ _ => ?_) (fun _ _ => ?_) ?_
  · exact mul_div_cancel_left₀ _ hs
  · exact mul_div_cancel₀ _ hs
  intro z _
  rw [chi_mul, ← mul_assoc, ← sq, chi_sq hs, one_mul]

private theorem mob_sub (t x : ZMod p) (hx : x ≠ 1) :
    t*x/(x-1) - t = t/(x-1) := by
  have hh := sub_ne_zero.mpr hx
  field_simp
  ring

private theorem mob_right (t x : ZMod p) (ht : t ≠ 0) (hx : x ≠ 1) :
    t*x/(x-1) / (t*x/(x-1) - t) = x := by
  rw [mob_sub t x hx]
  have hh := sub_ne_zero.mpr hx
  field_simp

private theorem mob_left (a t : ZMod p) (ht : t ≠ 0) (ha : a ≠ t) :
    t*(a/(a-t))/(a/(a-t)-1) = a := by
  have hh := sub_ne_zero.mpr ha
  rw [div_sub_one hh,sub_sub_cancel]
  field_simp

private theorem drop_term (g : ZMod p → ℂ) (z : ZMod p) (hz : g z = 0) :
    ∑ a, g a = ∑ a ∈ univ.erase z, g a := by
  rw [← sum_erase_add univ g (mem_univ z),hz,add_zero]


/-- The term with ratio one vanishes by the zero-frequency assumption.
The parameter s selects either square coset. -/
theorem coset_identity (hp : 2 < p) (t s : ZMod p) (ht : t ≠ 0) (hs : s ≠ 0)
    (F : ZMod p → ℂ) (hF : F 0 = 0) :
    ∑ z ∈ univ.erase 0, F (t * (s*z^2) / (s*z^2 - 1)) * star (F (t / (s*z^2 - 1))) =
      (∑ a, F a * star (F (a-t))) +
        chi s * ∑ a, (chi a * F a) * star (chi (a-t) * F (a-t)) := by
  let g (y : ZMod p) := F (t*y/(y-1)) * star (F (t/(y-1)))
  let w (a : ZMod p) := F a * star (F (a-t)) +
      chi s * ((chi a * F a) * star (chi (a-t) * F (a-t)))
  rw [mul_sum, ← sum_add_distrib]
  change (∑ z ∈ univ.erase 0, g (s*z^2)) = ∑ a, w a
  rw [← drop_term (fun z => g (s*z^2)) 0 (by simp [g,hF]), scaled_sq_sum hp s hs g,
    drop_term (fun y => (chi s * chi y + 1) * g y) 1 (by simp [g,hF]),
    drop_term w t (by simp [w,hF])]
  refine sum_bij' (fun y _ => t*y/(y-1)) (fun a _ => a/(a-t)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    apply sub_ne_zero.mp
    rw [mob_sub t y (mem_erase.mp hy).1]
    exact div_ne_zero ht (sub_ne_zero.mpr (mem_erase.mp hy).1)
  · intro a ha
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    apply sub_ne_zero.mp
    have hh := sub_ne_zero.mpr (mem_erase.mp ha).1
    rw [div_sub_one hh,sub_sub_cancel]
    exact div_ne_zero ht hh
  · exact fun y hy => mob_right t y ht (mem_erase.mp hy).1
  · exact fun a ha => mob_left a t ht (mem_erase.mp ha).1
  intro y hy
  have hy' := (mem_erase.mp hy).1
  have hn := div_ne_zero ht (sub_ne_zero.mpr hy')
  have he : chi (t*y/(y-1)) * chi (t/(y-1)) = chi y := by
    rw [show t*y/(y-1) = y * (t/(y-1)) by ring, chi_mul,
        mul_assoc, ← sq, chi_sq hn, mul_one]
  unfold g w
  rw [mob_sub t y hy',star_mul,star_chi]
  linear_combination -chi s * F (t*y/(y-1)) * star (F (t/(y-1))) * he

end Erdos432.Fourier

end

/-! ## Second -/

section

/-! A finite second moment for the pair of Fourier coefficients indexed
by their nonzero difference and ratio. -/
namespace Erdos432.Fourier
open Finset

variable {p : ℕ} [Fact p.Prime]

noncomputable def pairVal (F : ZMod p → ℂ) (t r : ZMod p) :=
  F (t*r/(r-1)) * star (F (t/(r-1)))

private theorem ratio_injective {t r u s : ZMod p} (ht : t ≠ 0) (hr : r ≠ 1) (hs : s ≠ 1)
    (ha : t*r/(r-1) = u*s/(s-1)) (hb : t/(r-1) = u/(s-1)) :
    t = u ∧ r = s := by
  have hn : t/(r-1) ≠ 0 := div_ne_zero ht (sub_ne_zero.mpr hr)
  have he : r = s := by
    apply mul_left_cancel₀ hn
    rw [div_mul_eq_mul_div,ha,hb,div_mul_eq_mul_div]
  rw [he] at hb
  exact ⟨(div_left_inj' (sub_ne_zero.mpr hs)).mp hb,he⟩

theorem pair_second (F : ZMod p → ℂ) (hF : F 0 = 0) :
    (∑ t ∈ univ.erase 0, ∑ r ∈ univ.erase 0, ‖pairVal F t r‖^2) ≤
      (∑ z, ‖F z‖^2)^2 := by
  let U := (univ : Finset (ZMod p)).erase 0
  let D := U ×ˢ (U.erase 1)
  let g (z : ZMod p × ZMod p) := (z.1*z.2/(z.2-1), z.1/(z.2-1))
  let w (z : ZMod p × ZMod p) := ‖F z.1‖^2 * ‖F z.2‖^2
  have hi : ∀ x ∈ D, ∀ y ∈ D, g x = g y → x = y := by
    rintro ⟨t,r⟩ hx ⟨u,s⟩ hy he
    obtain ⟨ht,hr⟩ := mem_product.mp hx
    have hs := (mem_product.mp hy).2
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact Prod.ext_iff.mpr (ratio_injective (mem_erase.mp ht).1
      (mem_erase.mp hr).1 (mem_erase.mp hs).1 ha hb)
  calc
    _ = ∑ t ∈ U, ∑ r ∈ U.erase 1, ‖pairVal F t r‖^2 := by
      apply sum_congr rfl
      intro t _
      have h1 : (1 : ZMod p) ∈ U := mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩
      have h0 : ‖pairVal F t 1‖^2 = 0 := by simp [pairVal,hF]
      have he := add_sum_erase U (fun r => ‖pairVal F t r‖^2) h1
      dsimp only at he
      rw [h0,zero_add] at he
      exact he.symm
    _ = ∑ z ∈ D.image g, w z := by
      rw [sum_image hi, show D = U ×ˢ (U.erase 1) from rfl, sum_product]
      simp only [pairVal,w,g,norm_mul,norm_star,mul_pow]
    _ ≤ ∑ z ∈ univ ×ˢ univ, w z := sum_le_sum_of_subset_of_nonneg
      (fun z _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) (fun _ _ _ => by unfold w; positivity)
    _ = _ := by rw [sum_product,sq,sum_mul_sum]

theorem pair_weighted (F : ZMod p → ℂ) (hF : F 0 = 0) (W : ZMod p → ZMod p → ℝ)
    (hW : ∀ t ≠ 0, ∀ r ≠ 0, W t r ≤ 2) :
    (∑ t ∈ univ.erase 0, ∑ r ∈ univ.erase 0, W t r * ‖pairVal F t r‖^2) ≤
      2*(∑ z, ‖F z‖^2)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_second F hF) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [mul_sum]
  exact sum_le_sum fun r hr =>
    mul_le_mul_of_nonneg_right (hW _ (mem_erase.mp ht).1 _ (mem_erase.mp hr).1) (sq_nonneg _)

/-- A uniform second moment under weights at most twice the uniform ones.
The Fourier transform is unnormalized, so the pair value is divided by p. -/
theorem half_pair_second (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    (W : ZMod p → ZMod p → ℝ) (hW : ∀ t ≠ 0, ∀ r ≠ 0, W t r ≤ 2) :
    (∑ t ∈ univ.erase 0, ∑ r ∈ univ.erase 0,
      W t r * ‖pairVal (ft (half R)) t r‖^2) / ((p:ℝ)^2 * ((p:ℝ)-1)^2) ≤ 128 := by
  have hf : ft (half R) 0 = 0 := by simp [ft,half_sum]
  have hpl : (2:ℝ) < p := by exact_mod_cast hp
  have hpp : 0 < (p:ℝ) := by linarith
  have hpm : 0 < (p:ℝ)-1 := by linarith
  have hsum : (∑ z, ‖half R z‖^2) ≤ 4*(p:ℝ) := calc
    _ ≤ ∑ _z : ZMod p, (2:ℝ)^2 := sum_le_sum fun z _ =>
      pow_le_pow_left₀ (norm_nonneg _) (half_norm R hp hR z) _
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; ring
  rw [div_le_iff₀ (by positivity)]
  refine (pair_weighted _ hf W hW).trans ?_
  rw [parseval]
  calc
    _ ≤ 2*((p:ℝ)*(8*((p:ℝ)-1)))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by positivity) _ 2
      exact mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) hpp.le
    _ = _ := by ring

end Erdos432.Fourier

end

/-! ## CosetSecond -/

section

/-! A second moment uniform even for a coset chosen separately at each shift. -/
namespace Erdos432.Fourier
open Finset
variable {p : ℕ} [Fact p.Prime]

private theorem coset_dominate (hp : 2 < p) (s : ZMod p) (hs : s ≠ 0) (g : ZMod p → ℝ)
    (h : ∀ y, 0 ≤ g y) (h₀ : g 0 = 0) :
    (∑ z ∈ univ.erase 0, g (s*z^2)) ≤ ∑ y ∈ univ.erase 0, 2*g y := by
  have he := scaled_sq_sum hp s hs (fun y => (g y:ℂ))
  have hh : ∀ y : ZMod p, ‖chi s * chi y + 1‖ ≤ 2 := by
    intro y
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_chi_eq_one hs, one_mul, norm_one]
    linarith [norm_chi_le y]
  calc
    _ ≤ ∑ z : ZMod p, g (s*z^2) := sum_le_univ_sum_of_nonneg (fun _ => h _)
    _ = ‖∑ z : ZMod p, (g (s*z^2) : ℂ)‖ := by
      rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg
        (fun _ _ => h _))]
    _ ≤ ∑ y : ZMod p, 2*g y := by
      rw [he]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro y _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h y)]
      exact mul_le_mul_of_nonneg_right (hh y) (h y)
    _ = _ := by rw [← sum_erase_add univ (fun y => 2*g y) (mem_univ 0),h₀,mul_zero,add_zero]

theorem half_coset_second (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    (s : ZMod p → ZMod p) (hs : ∀ t ≠ 0, s t ≠ 0) :
    (∑ t ∈ univ.erase 0, ∑ z ∈ univ.erase 0,
      ‖pairVal (ft (half R)) t (s t*z^2)‖^2) / ((p:ℝ)^2 * ((p:ℝ)-1)^2) ≤ 128 := by
  refine le_trans ?_ (half_pair_second R hp hR (fun _ _ => 2) (fun _ _ _ _ => le_rfl))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro t ht
  apply coset_dominate hp (s t) (hs t (mem_erase.mp ht).1)
    (fun y => ‖pairVal (ft (half R)) t y‖^2) (fun _ => sq_nonneg _)
  simp [pairVal,ft,half_sum]

end Erdos432.Fourier

end

/-! ## LocalMean -/

section

namespace Erdos432.Fourier
open Finset
variable {p : ℕ} [NeZero p]

/-- The two absolute values allow the choice of coset sign to depend on
any of the other random variables. DFTs are unnormalized. -/
noncomputable def loss (u v : ZMod p → ℂ) (t : ZMod p) : ℝ :=
  (‖u t‖ + ‖v t‖) / ((p:ℝ) * (p-1))

private theorem reduce_error (x δ : ℝ) (hx : 2 ≤ x) :
    (128*x^3 + 32*x^5*δ^2) / (x*(x-1))^2 / (x-1) ≤
      256 * (1/(x-1)^2 + δ^2) := by
  have hx' : 0 < x := by linarith
  have h : 0 < x-1 := by linarith
  apply (div_le_iff₀ h).mpr
  apply (div_le_iff₀ (by positivity : 0 < (x*(x-1))^2)).mpr
  have h₁ : 128*x^3 ≤ 256*x^2*(x-1) := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h₂ : 32*x^5*δ^2 ≤ 256*x^2*(x-1)^3*δ^2 := by
    have h₃ := pow_le_pow_left₀ hx'.le (by linarith : x ≤ 2*(x-1)) 3
    nlinarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 32*x^2*δ^2)]
  refine (add_le_add h₁ h₂).trans_eq ?_
  field_simp
  ring

theorem local_mean (hp : 2 < p) (u v : ZMod p → ℂ) (δ : ℝ)
    (hu : ∀ t, t ≠ 0 → ‖u t‖ ≤ 8 * (p:ℝ))
    (hv : ∑ t, ‖v t‖^2 ≤ 16 * (p:ℝ)^5 * δ^2) :
    (∑ t ∈ univ.erase 0, loss u v t ^ 2) / ((p:ℝ)-1) ≤
      256 * (1/((p:ℝ)-1)^2 + δ^2) := by
  have hx : 2 ≤ (p:ℝ) := by exact_mod_cast hp.le
  have hz : 0 < (p:ℝ)-1 := by linarith
  let S : Finset (ZMod p) := univ.erase 0
  have hs : (∑ t ∈ S, (‖u t‖ + ‖v t‖)^2) ≤
      128*(p:ℝ)^3 + 32*(p:ℝ)^5*δ^2 := by
    calc
      _ ≤ ∑ t ∈ S, (2*(8*(p:ℝ))^2 + 2*‖v t‖^2) := by
        apply sum_le_sum
        intro t ht
        have hb := pow_le_pow_left₀ (norm_nonneg _) (hu t (mem_erase.mp ht).1) 2
        nlinarith only [hb, sq_nonneg (‖u t‖ - ‖v t‖)]
      _ ≤ ∑ t : ZMod p, (2*(8*(p:ℝ))^2 + 2*‖v t‖^2) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ZMod.card, ← mul_sum]
        linarith
  refine le_trans ?_ (reduce_error _ δ hx)
  apply div_le_div_of_nonneg_right _ hz.le
  simp only [loss, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (sq_nonneg _))

end Erdos432.Fourier

end

/-! ## FromLocal -/

section

/-! Cauchy–Schwarz for the average over nonzero residues, followed by
factorization over independent primes. All Fourier data may vary with the index. -/

namespace Erdos432.Fourier
open Finset
variable {p : ℕ} [NeZero p]

private theorem local_cs (hp : 2 < p) (f g : ZMod p → ℂ) (u : ℝ) (hu : 0 ≤ u)
    (hf : (∑ t ∈ univ.erase 0, ‖f t‖^2) / ((p:ℝ)-1) ≤ 256*u^2)
    (hg : (∑ t ∈ univ.erase 0, ‖g t‖^2) / ((p:ℝ)-1) ≤ 128) :
    ‖(∑ t ∈ univ.erase 0, f t * star (g t)) / ((p:ℂ)-1)‖ ≤ 256*u := by
  have hpr : 2 < (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hnorm : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    rw [show (p:ℂ)-1 = (((p:ℝ)-1:ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]
  rw [norm_div, hnorm, div_le_iff₀ hpos]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have hgg := ((div_le_iff₀ hpos).mp (show
      (∑ t ∈ univ.erase 0, ‖g t‖^2) / ((p:ℝ)-1) ≤ 256 by linarith only [hg]))
  exact (mul_le_mul ((div_le_iff₀ hpos).mp hf) hgg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hpos.le)).trans_eq
    (by ring)

/-- A small first coordinate paired with any second coordinate having
bounded mean square. No independence of these two functions is needed. -/
theorem local_pair (hp : 2 < p) (f g : ZMod p → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : (∑ t ∈ univ.erase 0, ‖f t‖^2) / ((p:ℝ)-1) ≤ 256*(1/((p:ℝ)-1)^2 + δ^2))
    (hg : (∑ t ∈ univ.erase 0, ‖g t‖^2) / ((p:ℝ)-1) ≤ 128) :
    ‖(∑ t ∈ univ.erase 0, f t * star (g t)) / ((p:ℂ)-1)‖ ≤ 256*(1/((p:ℝ)-1)+δ) := by
  have hpr : 2 < (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ)-1 := by linarith
  exact local_cs hp f g _ (by positivity) (hf.trans (by
    rw [add_sq, div_pow, one_pow]
    linarith only [mul_nonneg (show 0 ≤ 2*(1/((p:ℝ)-1)) by positivity) hδ])) hg

/-- Product form of the ideal independent-residue estimate. Each marked
coordinate contributes one extra factor ε. Nonzero residues are exactly
the units when the moduli are prime. -/
theorem independent_pairs {ι : Type*} [DecidableEq ι] [Fintype ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hq : ∀ i, 2 < q i)
    (f g : ∀ i, ZMod (q i) → ℂ) (S : Finset ι) (δ ε : ℝ) (hδ : 0 ≤ δ)
    (hε : ∀ i ∈ S, 1/((q i:ℝ)-1)+δ ≤ ε)
    (hf : ∀ i ∈ S, (∑ t ∈ univ.erase 0, ‖f i t‖^2) / ((q i:ℝ)-1) ≤
      256*(1/((q i:ℝ)-1)^2 + δ^2))
    (hf' : ∀ i ∉ S, (∑ t ∈ univ.erase 0, ‖f i t‖^2) / ((q i:ℝ)-1) ≤ 128)
    (hg : ∀ i, (∑ t ∈ univ.erase 0, ‖g i t‖^2) / ((q i:ℝ)-1) ≤ 128) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => (univ : Finset (ZMod (q i))).erase 0),
        ∏ i, (f i (x i) * star (g i (x i)))) / (∏ i, ((q i:ℂ)-1))‖ ≤
      256^Fintype.card ι * ε^S.card := by
  rw [← prod_univ_sum (fun i => (univ : Finset (ZMod (q i))).erase 0)
      (fun i t => f i t * star (g i t)), ← prod_div_distrib, norm_prod]
  calc
    _ ≤ ∏ i, (256 * (if i ∈ S then ε else 1)) := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      split
      next hi =>
        exact (local_pair (hq i) _ _ δ hδ (hf i hi) (hg i)).trans
          (mul_le_mul_of_nonneg_left (hε i hi) (by norm_num))
      next hi =>
        exact local_cs (hq i) _ _ 1 (by norm_num)
          ((hf' i hi).trans (by norm_num)) (hg i)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem _ S (fun _ => ε),
        univ_inter, prod_const]

end Erdos432.Fourier

end

/-! ## Bias -/

section

namespace Erdos432.Fourier
open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def selfCorr (g : ZMod p → ℂ) (t : ZMod p) : ℂ :=
  ∑ a, g a * star (g (a-t))

noncomputable def twist (R : Finset (ZMod p)) (a : ZMod p) : ℂ :=
  chi a * ft (half R) a

def LowBias (R : Finset (ZMod p)) (δ : ℝ) : Prop :=
  ∀ j : ZMod p, ‖∑ z ∈ R, chi (z+j)‖ ≤ R.card * δ

private theorem flat_corr (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    (t : ZMod p) (ht : t ≠ 0) : ‖selfCorr (ft (half R)) t‖ ≤ 8 * (p:ℝ) := by
  have h₀ : (∑ z : ZMod p, ZMod.stdAddChar (-(t*z))) = 0 := by
    simp only [show ∀ z : ZMod p, -(t*z) = z*(-t) by intro z; ring,
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), neg_ne_zero.mpr ht, if_false, Nat.cast_zero]
  unfold selfCorr
  rw [corr_ft, norm_mul, Complex.norm_natCast, mul_comm 8]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₁ : ft (fun z => half R z * star (half R z)) t =
      ∑ z, (half R z * star (half R z) - 1) * ZMod.stdAddChar (-(t*z)) := by
    simp only [ft, sub_mul, one_mul, sum_sub_distrib, h₀, sub_zero]
  rw [h₁]
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    using (half_error R hp hR)

private theorem twist_sq (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1) :
    ∑ a, ‖twist R a‖^2 ≤ 4 * (p:ℝ)^2 := by
  calc
    _ ≤ ∑ a, ‖ft (half R) a‖^2 := by
      apply sum_le_sum
      intro a _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [twist, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_chi_le _)
    _ = (p:ℝ) * ∑ z, ‖half R z‖^2 := parseval _
    _ ≤ (p:ℝ) * ∑ _z : ZMod p, (2:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (half_norm R hp hR z) _)
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring

private theorem twist_corr (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    (δ : ℝ) (hd : LowBias R δ) :
    ∑ t, ‖selfCorr (twist R) t‖^2 ≤ 16 * (p:ℝ)^5 * δ^2 := by
  let B := Real.sqrt p * (2 * (p:ℝ) * δ)
  have h (j : ZMod p) : ‖ft (twist R) j‖ ≤ B := by
    unfold twist
    rw [norm_ft_chi_ft hp]
    have hsum : (∑ z : ZMod p, chi (z + j)) = 0 := by
      rw [show (∑ z : ZMod p, chi (z+j)) = ∑ z : ZMod p, chi z from
        Equiv.sum_comp (Equiv.addRight j) chi, sum_chi hp]
    exact mul_le_mul_of_nonneg_left
      (half_correlation R hp hR (fun z => chi (z+j)) hsum δ (hd j)) (Real.sqrt_nonneg _)
  refine (correlation_bound _ B h).trans ?_
  refine (mul_le_mul_of_nonneg_left (twist_sq R hp hR) (sq_nonneg B)).trans_eq ?_
  unfold B
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- Averaged squared loss at a nonzero frequency. The two absolute values
control either sign in the average over a coset of squares. -/
theorem spectator_bound (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    (δ : ℝ) (hd : LowBias R δ) :
    (∑ t ∈ univ.erase 0, loss (selfCorr (ft (half R))) (selfCorr (twist R)) t ^ 2) /
      ((p:ℝ)-1) ≤ 256 * (1/((p:ℝ)-1)^2 + δ^2) :=
  local_mean hp _ _ δ (flat_corr R hp hR) (twist_corr R hp hR δ hd)

end Erdos432.Fourier

end

/-! ## Signed -/

section

namespace Erdos432.Fourier
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- Mean of the normalized Fourier pair over one square coset. -/
noncomputable def orbit (R : Finset (ZMod p)) (t s : ZMod p) : ℂ :=
  (∑ z ∈ univ.erase 0, pairVal (ft (half R)) t (s*z^2)) / ((p:ℂ) * (p-1))

theorem orbit_bound (R : Finset (ZMod p)) (hp : 2 < p) (t s : ZMod p)
    (ht : t ≠ 0) (hs : s ≠ 0) :
    ‖orbit R t s‖ ≤ loss (selfCorr (ft (half R))) (selfCorr (twist R)) t := by
  have hpr : 2 < (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hnorm : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    rw [show (p:ℂ)-1 = (((p:ℝ)-1:ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]
  unfold orbit pairVal loss
  rw [coset_identity hp t s ht hs _ (by simp [ft,half_sum]), norm_div, norm_mul,
    Complex.norm_natCast, hnorm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_chi_eq_one hs, one_mul]
  exact le_rfl

variable {ι : Type*}

/-- The second history may be dependent. Only the shift marginal is fixed. -/
theorem signed_local (R : Finset (ZMod p)) (hp : 2 < p) (hR : 2*R.card = p+1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hd : LowBias R δ)
    (I : Finset ι) (w : ι → ℝ) (t s : ι → ZMod p) (g : ι → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ht : ∀ i ∈ I, t i ≠ 0) (hs : ∀ i ∈ I, s i ≠ 0)
    (ht' : ∀ a : ZMod p, a ≠ 0 → (∑ i ∈ I.filter (fun i => t i = a), w i) = 1/((p:ℝ)-1))
    (hg : ∑ i ∈ I, w i * ‖g i‖^2 ≤ 128) :
    ‖∑ i ∈ I, (w i : ℂ) * orbit R (t i) (s i) * star (g i)‖ ≤
      256 * (1/((p:ℝ)-1)+δ) := by
  let L := loss (selfCorr (ft (half R))) (selfCorr (twist R))
  let u := 1/((p:ℝ)-1)+δ
  have hpl : (2:ℝ) < p := by exact_mod_cast hp
  have hpm : 0 < (p:ℝ)-1 := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hsq : ∑ i ∈ I, w i * ‖orbit R (t i) (s i)‖^2 ≤ 256 * u^2 := by
    calc
      _ ≤ ∑ i ∈ I, w i * (L (t i))^2 := by
        exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (orbit_bound R hp _ _ (ht i hi) (hs i hi)) _) (hw i hi)
      _ = (∑ a ∈ univ.erase 0, L a ^ 2) / ((p:ℝ)-1) := by
        have hmap : ∀ i ∈ I, t i ∈ univ.erase 0 := fun i hi => mem_erase.mpr ⟨ht i hi,mem_univ _⟩
        rw [← sum_fiberwise_of_maps_to hmap, div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro a ha
        have he : ∑ i ∈ I.filter (fun i => t i = a), w i * L (t i)^2 =
            ∑ i ∈ I.filter (fun i => t i = a), w i * L a^2 := by
          exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        rw [he, ← sum_mul, ht' a (mem_erase.mp ha).1, one_div, mul_comm]
      _ ≤ _ := (spectator_bound R hp hR δ hd).trans (by
        unfold u
        rw [add_sq, div_pow, one_pow]
        linarith [show 0 ≤ 2*(1/((p:ℝ)-1))*δ by positivity])
  refine (norm_sum_le _ _).trans ?_
  apply le_of_sq_le_sq _ (by change 0 ≤ 256*u; positivity)
  have hf i (hi : i ∈ I) := mul_nonneg (hw i hi) (sq_nonneg ‖orbit R (t i) (s i)‖)
  have hg' i (hi : i ∈ I) := mul_nonneg (hw i hi) (sq_nonneg ‖g i‖)
  refine (sum_sq_le_sum_mul_sum_of_sq_eq_mul I hf hg' ?_).trans ?_
  · intro i hi
    rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    ring
  · exact (mul_le_mul hsq (hg.trans (by norm_num : (128:ℝ) ≤ 256)) (sum_nonneg hg')
        (by positivity)).trans_eq (by unfold u; ring)

end Erdos432.Fourier

end

/-! ## LiftTV -/

section

/-! Restricting a lift of residue weights to a set supporting the original
weights is an L¹ contraction when mass is preserved and added pointwise. -/
namespace Erdos432.Fourier
open Finset
section Finite
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem lift_mass (U : Finset α) (v u : α → ℝ) (hvu : ∑ a, v a = ∑ a, u a)
    (hu : ∀ a ∉ U, u a = 0) (hv : ∀ a, 0 ≤ v a) (hle : ∀ a ∈ U, v a ≤ u a) :
    ∑ a, |v a-u a| = 2 * ∑ a ∈ Uᶜ, v a := by
  have h₁ : ∑ a ∈ Uᶜ, u a = 0 := sum_eq_zero (fun a h => hu _ (mem_compl.mp h))
  have h₂ : ∑ a ∈ U, |v a-u a| = ∑ a ∈ U, (u a - v a) := by
    apply sum_congr rfl
    intro a ha
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle a ha))]
  have h₃ : ∑ a ∈ Uᶜ, |v a-u a| = ∑ a ∈ Uᶜ, v a := by
    apply sum_congr rfl
    intro a ha
    rw [hu a (mem_compl.mp ha),sub_zero,abs_of_nonneg (hv a)]
  rw [← sum_add_sum_compl U v, ← sum_add_sum_compl U u, h₁] at hvu
  rw [← sum_add_sum_compl U,h₂,h₃,sum_sub_distrib]
  linarith only [hvu]

theorem lift_tv (U : Finset α) (w v u : α → ℝ) (hvu : ∑ a, v a = ∑ a, u a)
    (hw : ∀ a ∉ U, w a = 0) (hu : ∀ a ∉ U, u a = 0) (hv : ∀ a, 0 ≤ v a)
    (hle : ∀ a ∈ U, v a ≤ u a) :
    (∑ a, |w a-u a|) ≤ ∑ a, |w a-v a| := by
  have h₁ : ∑ a ∈ Uᶜ, u a = 0 := sum_eq_zero (fun a h => hu _ (mem_compl.mp h))
  have h₂ : ∑ a ∈ Uᶜ, |w a-u a| = 0 := by
    apply sum_eq_zero
    intro a ha
    simp [hw a (mem_compl.mp ha),hu a (mem_compl.mp ha)]
  have h₃ : ∑ a ∈ Uᶜ, |w a-v a| = ∑ a ∈ Uᶜ, v a := by
    apply sum_congr rfl
    intro a ha
    rw [hw a (mem_compl.mp ha),zero_sub,abs_neg,abs_of_nonneg (hv a)]
  rw [← sum_add_sum_compl U v, ← sum_add_sum_compl U u, h₁] at hvu
  rw [← sum_add_sum_compl U _ ,h₂,add_zero,← sum_add_sum_compl U (fun a => |w a-v a|),h₃]
  calc
    _ ≤ ∑ a ∈ U, (|w a-v a| + (u a-v a)) := by
      apply sum_le_sum
      intro a ha
      exact (abs_sub_le _ _ _).trans_eq (by
        rw [abs_sub_comm (v a) (u a), abs_of_nonneg (sub_nonneg.mpr (hle a ha))])
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib]; linarith only [hvu]

theorem lift_tv_twice (U : Finset α) (w v u : α → ℝ) (hvu : ∑ a, v a = ∑ a, u a)
    (hw : ∀ a ∉ U, w a = 0) (hu : ∀ a ∉ U, u a = 0) (hv : ∀ a, 0 ≤ v a)
    (hle : ∀ a ∈ U, v a ≤ u a) :
    (∑ a, |w a-u a|) ≤ 2 * ∑ a, |w a-v a| := by
  exact (lift_tv U w v u hvu hw hu hv hle).trans (le_mul_of_one_le_left
    (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))

theorem lift_tv_complex (U : Finset α) (w v u : α → ℝ) (hvu : ∑ a, v a = ∑ a, u a)
    (hw : ∀ a ∉ U, w a = 0) (hu : ∀ a ∉ U, u a = 0) (hv : ∀ a, 0 ≤ v a)
    (hle : ∀ a ∈ U, v a ≤ u a) :
    (∑ a, ‖(w a:ℂ)-(u a:ℂ)‖) ≤ ∑ a, ‖(w a:ℂ)-(v a:ℂ)‖ := by
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
    (show (∑ a, |w a-u a|) ≤ ∑ a, |w a-v a| from lift_tv U w v u hvu hw hu hv hle)

end Finite

section CRT
variable {Q D : ℕ} [NeZero Q] [NeZero D]

noncomputable def crtMarginal (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) (x : ZMod Q) : ℝ :=
  ∑ y : ZMod D, w ((ZMod.chineseRemainder h).symm (x,y))

noncomputable def plainLift (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) (a : ZMod (Q*D)) : ℝ :=
  crtMarginal h w (ZMod.chineseRemainder h a).1 / D

noncomputable def unitLift (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) (a : ZMod (Q*D)) : ℝ :=
  if (ZMod.chineseRemainder h a).2.val.Coprime D then
    crtMarginal h w (ZMod.chineseRemainder h a).1 / D.totient else 0

private theorem sum_crt (h : Q.Coprime D) (f : ZMod (Q*D) → ℝ) :
    ∑ a, f a = ∑ x : ZMod Q, ∑ y : ZMod D, f ((ZMod.chineseRemainder h).symm (x,y)) := by
  rw [← (ZMod.chineseRemainder h).symm.toEquiv.sum_comp f,Fintype.sum_prod_type]
  rfl

theorem plainLift_mass (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) :
    ∑ a, plainLift h w a = ∑ a, w a := by
  have hd : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [sum_crt h (plainLift h w),sum_crt h w]
  apply sum_congr rfl
  intro x _
  simp only [plainLift,RingEquiv.apply_symm_apply,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd]
  rfl

theorem unitLift_mass (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) :
    ∑ a, unitLift h w a = ∑ a, w a := by
  have hφ : (D.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  have hc : (univ.filter (fun y : ZMod D => y.val.Coprime D)).card = D.totient := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr ZMod.unitsEquivCoprime,
      ZMod.card_units_eq_totient]
  rw [sum_crt h (unitLift h w),sum_crt h w]
  apply sum_congr rfl
  intro x _
  simp only [unitLift,RingEquiv.apply_symm_apply,← sum_filter,sum_const,nsmul_eq_mul,hc]
  rw [mul_div_cancel₀ _ hφ]
  rfl

/-- Replace a real measure supported on the D-units by the uniform D-unit lift.
Its distance is bounded by the distance to the unrestricted D-lift. -/
theorem crt_lift_tv (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ a, ¬(ZMod.chineseRemainder h a).2.val.Coprime D → w a = 0) :
    (∑ a, ‖(w a:ℂ)-(unitLift h w a:ℂ)‖) ≤ ∑ a, ‖(w a:ℂ)-(plainLift h w a:ℂ)‖ := by
  let U : Finset (ZMod (Q*D)) :=
    univ.filter fun a => (ZMod.chineseRemainder h a).2.val.Coprime D
  have hφ : (0:ℝ) < D.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hn (x : ZMod Q) : 0 ≤ crtMarginal h w x := sum_nonneg fun _ _ => hw _
  refine lift_tv_complex U w (plainLift h w) (unitLift h w)
    ((plainLift_mass h w).trans (unitLift_mass h w).symm) ?_ ?_ ?_ ?_
  · exact fun a ha => hs a (fun he => ha (mem_filter.mpr ⟨mem_univ _,he⟩))
  · intro a ha
    exact if_neg (fun he => ha (mem_filter.mpr ⟨mem_univ _,he⟩))
  · exact fun a => div_nonneg (hn _) (Nat.cast_nonneg _)
  · intro a ha
    rw [unitLift, if_pos (mem_filter.mp ha).2,plainLift]
    exact div_le_div_of_nonneg_left (hn _) hφ (by exact_mod_cast Nat.totient_le D)

end CRT
end Erdos432.Fourier

end

/-! ## LiftFourier -/

section

/-! Discrepancy between a measure on a cyclic group and its lift from a quotient. -/
namespace Erdos432.Fourier
open Finset

variable (Q D : ℕ) [NeZero Q] [NeZero D]

private theorem kernel_dvd (b : ZMod (Q*D)) :
    b*(Q : ZMod (Q*D)) = 0 ↔ D ∣ b.val := by
  have h := ZMod.natCast_zmod_eq_zero_iff_dvd (Q*b.val) (Q*D)
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm (Q : ZMod (Q*D)),
    Nat.mul_dvd_mul_iff_left (NeZero.pos Q)] at h

theorem ft_invariant (g : ZMod (Q*D) → ℂ) (hg : ∀ a, g (a+Q) = g a)
    (b : ZMod (Q*D)) (hb : ¬ D ∣ b.val) : ft g b = 0 := by
  have he : ft g b * ZMod.stdAddChar (-(b*(Q:ZMod (Q*D)))) = ft g b := by
    unfold ft
    rw [sum_mul]
    refine (sum_congr rfl ?_).trans (Equiv.sum_comp (Equiv.addRight (Q : ZMod (Q*D)))
      (fun a => g a * ZMod.stdAddChar (-(b*a))))
    intro a _
    change _ = g (a+(Q:ZMod (Q*D))) * ZMod.stdAddChar (-(b*(a+(Q:ZMod (Q*D)))))
    rw [hg,mul_add,neg_add,AddChar.map_add_eq_mul,mul_assoc]
  apply (mul_right_eq_self₀.mp he).resolve_left
  intro h
  rw [← (ZMod.stdAddChar (N := Q*D)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
      neg_eq_zero, kernel_dvd] at h
  exact hb h

theorem lift_discrepancy (v g : ZMod (Q*D) → ℂ)
    (h : ∀ b : ZMod (Q*D), D ∣ b.val → ft v b = ft g b)
    (hg : ∀ a, g (a + Q) = g a) :
    (∑ a, ‖v a-g a‖)^2 ≤
      ∑ b ∈ univ.filter (fun b : ZMod (Q*D) => ¬ D ∣ b.val), ‖ft v b‖^2 := by
  let u a := v a-g a
  have hu (b) : ft u b = ft v b - ft g b := by
    simp only [ft,u,sub_mul,sum_sub_distrib]
  calc
    _ ≤ ((Q*D:ℕ):ℝ) * ∑ a, ‖u a‖^2 := by
      simpa only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
        using sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod (Q*D) => (1:ℝ)) (fun a => ‖u a‖)
    _ = ∑ b, ‖ft u b‖^2 := (parseval _).symm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro b _
      rw [hu]
      by_cases hb : D ∣ b.val
      · simp [hb, h b hb]
      · simp [hb,ft_invariant Q D g hg b hb]

theorem ft_of_fibres (v g : ZMod (Q*D) → ℂ)
    (h : ∀ i ∈ range Q,
      ∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i), v a =
      ∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i), g a)
    (b : ZMod (Q*D)) (hb : D ∣ b.val) : ft v b = ft g b := by
  have hm : ∀ a ∈ (univ : Finset (ZMod (Q*D))), a.val % Q ∈ range Q :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (NeZero.pos Q))
  have hk (a : ZMod (Q*D)) : b*((a.val%Q:ℕ) : ZMod (Q*D)) = b*a := by
    have hnat := congrArg (fun n : ℕ => (n : ZMod (Q*D))) (Nat.mod_add_div a.val Q)
    dsimp only at hnat
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hnat
    simpa only [mul_add, ← mul_assoc, (kernel_dvd Q D b).mpr hb, zero_mul, add_zero] using
      congrArg (fun x => b*x) hnat
  unfold ft
  rw [← sum_fiberwise_of_maps_to (g := fun a => a.val % Q) hm,
      ← sum_fiberwise_of_maps_to (g := fun a => a.val % Q) hm
        (fun a => g a * ZMod.stdAddChar (-(b*a)))]
  apply sum_congr rfl
  intro i hi
  have hf (v : ZMod (Q*D) → ℂ) :
      ∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i),
        v a * ZMod.stdAddChar (-(b*a)) =
      (∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i), v a) *
        ZMod.stdAddChar (-(b*(i : ZMod (Q*D)))) := by
    rw [sum_mul]
    exact sum_congr rfl fun a ha => by rw [← (mem_filter.mp ha).2, hk]
  rw [hf,hf,h i hi]

theorem lift_fibres (v g : ZMod (Q*D) → ℂ)
    (h : ∀ i ∈ range Q,
      ∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i), v a =
      ∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i), g a)
    (hg : ∀ a, g (a + Q) = g a) :
    (∑ a, ‖v a-g a‖)^2 ≤
      ∑ b ∈ univ.filter (fun b : ZMod (Q*D) => ¬ D ∣ b.val), ‖ft v b‖^2 :=
  lift_discrepancy Q D v g (ft_of_fibres Q D v g h) hg

end Erdos432.Fourier

end

/-! ## LiftApply -/

section

namespace Erdos432.Fourier
open Finset

variable {Q D : ℕ} [NeZero Q] [NeZero D]

private theorem crt_first_val (h : Q.Coprime D) (a : ZMod (Q*D)) :
    (ZMod.chineseRemainder h a).1.val = a.val % Q := by
  have he : (ZMod.chineseRemainder h a).1 = (a.val:ZMod Q) := by
    have hn := map_natCast (ZMod.chineseRemainder h) a.val
    rw [ZMod.natCast_zmod_val] at hn
    rw [hn]
    rfl
  rw [he, ZMod.val_natCast]

theorem plainLift_fibres (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) (i : ℕ) :
    ∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i), (w a:ℂ) =
    ∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i), (plainLift h w a:ℂ) := by
  have hd : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hex (f : ZMod (Q*D) → ℝ) :
      ∑ a ∈ univ.filter (fun a : ZMod (Q*D) => a.val % Q = i), f a =
        ∑ x : ZMod Q, if x.val = i then crtMarginal h f x else 0 := by
    rw [sum_filter,← (ZMod.chineseRemainder h).symm.toEquiv.sum_comp
      (fun a => if a.val % Q = i then f a else 0),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    change (∑ y : ZMod D, if ((ZMod.chineseRemainder h).symm (x,y)).val % Q = i
      then f ((ZMod.chineseRemainder h).symm (x,y)) else 0) = _
    simp only [← crt_first_val h, RingEquiv.apply_symm_apply]
    by_cases hi : x.val = i <;> simp [hi,crtMarginal]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum,hex,hex]
  have he (x : ZMod Q) : crtMarginal h (plainLift h w) x = crtMarginal h w x := by
    simp only [crtMarginal,plainLift,RingEquiv.apply_symm_apply,sum_const,card_univ,
      ZMod.card,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hd]
  simp only [he]

omit [NeZero Q] in
theorem plainLift_invariant (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) (a : ZMod (Q*D)) :
    plainLift h w (a+Q) = plainLift h w a := by
  unfold plainLift
  rw [map_add, map_natCast]
  change crtMarginal h w ((ZMod.chineseRemainder h a).1 + (Q:ZMod Q)) / D = _
  rw [ZMod.natCast_self,add_zero]

theorem plainLift_discrepancy (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ) :
    (∑ a, ‖(w a:ℂ)-(plainLift h w a:ℂ)‖)^2 ≤
      ∑ b ∈ univ.filter (fun b : ZMod (Q*D) => ¬ D ∣ b.val), ‖ft (fun a => (w a:ℂ)) b‖^2 :=
  lift_fibres Q D _ _ (fun i _ => plainLift_fibres h w i)
    (fun a => congrArg Complex.ofReal (plainLift_invariant h w a))

/-- A unit-supported weight has discrepancy from the uniform unit lift at
most the Fourier energy on frequencies not factoring through Q. -/
theorem unitLift_discrepancy (h : Q.Coprime D) (w : ZMod (Q*D) → ℝ)
    (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ a, ¬(ZMod.chineseRemainder h a).2.val.Coprime D → w a = 0) :
    (∑ a, ‖(w a:ℂ)-(unitLift h w a:ℂ)‖)^2 ≤
      ∑ b ∈ univ.filter (fun b : ZMod (Q*D) => ¬ D ∣ b.val), ‖ft (fun a => (w a:ℂ)) b‖^2 :=
  (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
    (crt_lift_tv h w hw hs) 2).trans (plainLift_discrepancy h w)

end Erdos432.Fourier

end

/-! ## Transfer -/

section

/-! A finite averaged transfer bound. The spectator product may have repeated
factors, and no independence of its prime divisors is needed. -/
namespace Erdos432.Fourier
open Finset Erdos432.Large
variable {ι : Type*}

def frequencies (Q D T : ℕ) := (farey T).filter fun z => z.1 ∣ Q*D ∧ ¬ z.1 ∣ Q

private theorem forced_prime (q Q : ℕ) (hq : 0 < q) (hQ : ¬ q ∣ Q) :
    ∃ p : ℕ, p.Prime ∧ ∀ d : ℕ, q ∣ Q*d → p ∣ d := by
  have hg := Nat.gcd_pos_of_pos_left Q hq
  have hn : q / Nat.gcd q Q ≠ 1 := by
    intro he
    have he' := Nat.mul_div_cancel' (Nat.gcd_dvd_left q Q)
    rw [he, mul_one] at he'
    exact hQ (he' ▸ Nat.gcd_dvd_right q Q)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hn
  refine ⟨p,hp,?_⟩
  intro d hd
  apply dvd_trans hp'
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left q Q) hg.ne', ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right q Q)]
  exact hd

theorem transfer_cover (I : Finset ι) (w : ι → ℝ) (D : ι → ℕ) (Q T : ℕ) (δ : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hd : 0 ≤ δ)
    (hp : ∀ p : ℕ, p.Prime → (∑ i ∈ I.filter (fun i => p ∣ D i), w i) ≤ δ) :
    ∀ z ∈ farey T, (∑ i ∈ I.filter (fun i => z ∈ frequencies Q (D i) T), w i) ≤ δ := by
  intro z hz
  by_cases h : z.1 ∣ Q
  · have hem : I.filter (fun i => z ∈ frequencies Q (D i) T) = ∅ := by
      ext
      simp [frequencies,h]
    rwa [hem,sum_empty]
  obtain ⟨p,hpr,hf⟩ := forced_prime z.1 Q (mem_farey.mp hz).1 h
  refine le_trans ?_ (hp p hpr)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i hi _ => hw i (mem_filter.mp hi).1)
  intro i hi
  obtain ⟨hi',hzi⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi',hf _ (mem_filter.mp hzi).2.1⟩

private theorem switch_weight {β : Type*} [DecidableEq β] (I : Finset ι) (S : Finset β)
    (G : ι → Finset β) (w : ι → ℝ) (b : β → ℝ) (hg : ∀ i ∈ I, G i ⊆ S) :
    (∑ i ∈ I, w i * ∑ z ∈ G i, b z) =
      ∑ z ∈ S, (∑ i ∈ I.filter (fun i => z ∈ G i), w i) * b z := by
  calc
    _ = ∑ i ∈ I, ∑ z ∈ S, if z ∈ G i then w i * b z else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hg i hi),mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [sum_mul,sum_filter]

theorem transfer_second (I : Finset ι) (w E : ι → ℝ) (X T : ℕ) (A : Finset ℕ)
    (f : ℕ → ℂ) (G : ι → Finset (ℕ × ℕ)) (δ : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (ha : ∀ a ∈ A, a ≤ X) (hg : ∀ i ∈ I, G i ⊆ farey T)
    (he : ∀ i ∈ I, E i^2 ≤ 4 * ∑ z ∈ G i, ‖waveW A f ((z.2:ℝ)/z.1)‖^2)
    (hd : 0 ≤ δ) (hz : ∀ z ∈ farey T, (∑ i ∈ I.filter (fun i => z ∈ G i), w i) ≤ δ) :
    (∑ i ∈ I, w i * E i^2) ≤
      128 * δ * max (X:ℝ) ((T:ℝ)^2) * ∑ a ∈ A, ‖f a‖^2 := by
  let b := fun z : ℕ × ℕ => ‖waveW A f ((z.2:ℝ)/z.1)‖^2
  calc
    _ ≤ 4 * ∑ i ∈ I, w i * ∑ z ∈ G i, b z := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
    _ ≤ 4 * (δ * ∑ z ∈ farey T, b z) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [switch_weight _ _ _ _ _ hg]
      conv_rhs => rw [mul_sum]
      exact sum_le_sum fun z h => mul_le_mul_of_nonneg_right (hz z h) (sq_nonneg _)
    _ ≤ 4 * (δ * (32 * max (X:ℝ) ((T:ℝ)^2) * ∑ a ∈ A, ‖f a‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (full_large_sieve X T A ha f) hd)
        (by norm_num)
    _ = _ := by ring

theorem weighted_jensen (I : Finset ι) (w E : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hsum : ∑ i ∈ I, w i ≤ 1) : (∑ i ∈ I, w i * E i)^2 ≤ ∑ i ∈ I, w i * E i^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*E i)
  have he : (∑ i ∈ I, Real.sqrt (w i)*(Real.sqrt (w i)*E i)) = ∑ i ∈ I, w i * E i := by
    apply sum_congr rfl
    intro i hi
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hw i hi)]
  have h1 : (∑ i ∈ I, Real.sqrt (w i)^2) = ∑ i ∈ I, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have h2 : (∑ i ∈ I, (Real.sqrt (w i)*E i)^2) = ∑ i ∈ I, w i * E i^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [he,h1,h2] at cs
  exact cs.trans (mul_le_of_le_one_left (sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) (sq_nonneg _)) hsum)

theorem transfer_mean (I : Finset ι) (w E : ι → ℝ) (X T : ℕ) (A : Finset ℕ)
    (f : ℕ → ℂ) (G : ι → Finset (ℕ × ℕ)) (δ : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (ha : ∀ a ∈ A, a ≤ X) (hg : ∀ i ∈ I, G i ⊆ farey T)
    (he : ∀ i ∈ I, E i^2 ≤ 4 * ∑ z ∈ G i, ‖waveW A f ((z.2:ℝ)/z.1)‖^2)
    (hd : 0 ≤ δ) (hz : ∀ z ∈ farey T, (∑ i ∈ I.filter (fun i => z ∈ G i), w i) ≤ δ)
    (hsum : ∑ i ∈ I, w i ≤ 1) :
    (∑ i ∈ I, w i * E i)^2 ≤
      128 * δ * max (X:ℝ) ((T:ℝ)^2) * ∑ a ∈ A, ‖f a‖^2 :=
  (weighted_jensen I w E hw hsum).trans (transfer_second I w E X T A f G δ hw ha hg he hd hz)

end Erdos432.Fourier

end

/-! ## Occurrence -/

section

/-! Occurrence probabilities for products of prime slots and an averaged
multi-cell estimate. -/
namespace Erdos432.Fourier
open Finset Erdos432.Large
variable {ι κ β : Type*}

private theorem prime_divides_slot {p : ℕ} (hp : p.Prime) (J : Finset κ)
    (P : κ → ℕ) (hP : ∀ j ∈ J, (P j).Prime) (hd : p ∣ ∏ j ∈ J, P j) :
    ∃ j ∈ J, P j = p := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_dvd_one hd).elim
  | @insert j J hj ih =>
    rw [prod_insert hj] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact ⟨j,mem_insert_self _ _,((Nat.prime_dvd_prime_iff_eq hp
        (hP j (mem_insert_self _ _))).mp h).symm⟩
    obtain ⟨k,hk,he⟩ := ih (fun k hk => hP k (mem_insert_of_mem hk)) h
    exact ⟨k,mem_insert_of_mem hk,he⟩

/-- Any prime dividing a product must occur in some prime slot. Each slot
may have its own atom bound. No independence or distinctness is assumed. -/
theorem prime_occurrence (I : Finset ι) (J : Finset κ) (w : ι → ℝ) (P : ι → κ → ℕ)
    (η : κ → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (hP : ∀ i ∈ I, ∀ j ∈ J, (P i j).Prime)
    (hη : ∀ p : ℕ, p.Prime → ∀ j ∈ J, (∑ i ∈ I.filter (fun i => P i j = p), w i) ≤ η j) :
    ∀ p : ℕ, p.Prime →
      (∑ i ∈ I.filter (fun i => p ∣ ∏ j ∈ J, P i j), w i) ≤ ∑ j ∈ J, η j := by
  intro p hp
  refine le_trans ?_ (sum_le_sum (hη p hp))
  simp only [sum_filter]
  rw [sum_comm (s := J)]
  apply sum_le_sum
  intro i hi
  have hn : ∀ j ∈ J, 0 ≤ if P i j = p then w i else 0 := by
    intro j _
    split
    · exact hw i hi
    exact le_rfl
  split
  next hd =>
    obtain ⟨j,hj,he⟩ := prime_divides_slot hp J (P i) (hP i hi) hd
    exact (if_pos he).symm.le.trans (single_le_sum hn hj)
  exact sum_nonneg hn

private theorem cell_envelope (X T : ℕ) (A : Finset ℕ) (f : ℕ → ℂ) (C : ℝ)
    (ht : T^2 ≤ X) (hc : ∀ a ∈ A, (X:ℝ) * ‖f a‖ ≤ C) :
    max (X:ℝ) ((T:ℝ)^2) * (∑ a ∈ A, ‖f a‖^2) ≤ C * ∑ a ∈ A, ‖f a‖ := by
  rw [max_eq_left (by exact_mod_cast ht : (T:ℝ)^2 ≤ X),mul_sum,mul_sum]
  apply sum_le_sum
  intro a ha
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc a ha) (norm_nonneg _)

/-- Cells can have unequal scales, amplitude bounds and denominator cutoffs.
The total loss uses one power of the number of cells, by Cauchy–Schwarz.
A prime-incidence estimate, for example prime_occurrence, suffices. -/
theorem multicell_transfer (I : Finset ι) (J : Finset β) (w : ι → ℝ)
    (E : ι → β → ℝ) (X T Q : β → ℕ) (D : ι → ℕ)
    (A : β → Finset ℕ) (f : β → ℕ → ℂ) (C δ : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hsum : ∑ i ∈ I, w i ≤ 1)
    (ha : ∀ j ∈ J, ∀ a ∈ A j, a ≤ X j)
    (ht : ∀ j ∈ J, (T j)^2 ≤ X j)
    (hc : ∀ j ∈ J, ∀ a ∈ A j, (X j:ℝ) * ‖f j a‖ ≤ C)
    (hL : (∑ j ∈ J, ∑ a ∈ A j, ‖f j a‖) ≤ 1)
    (hC : 0 ≤ C) (hd : 0 ≤ δ)
    (hp : ∀ p : ℕ, p.Prime → (∑ i ∈ I.filter (fun i => p ∣ D i), w i) ≤ δ)
    (he : ∀ i ∈ I, ∀ j ∈ J,
      E i j ^ 2 ≤ 4 * ∑ z ∈ frequencies (Q j) (D i) (T j),
        ‖waveW (A j) (f j) ((z.2:ℝ)/z.1)‖^2) :
    (∑ i ∈ I, w i * ∑ j ∈ J, E i j)^2 ≤ 128 * J.card * C * δ := by
  let e (j : β) := ∑ i ∈ I, w i * E i j
  have hj : ∀ j ∈ J, e j ^ 2 ≤ (128 * δ * C) * ∑ a ∈ A j, ‖f j a‖ := by
    intro j hj
    refine (transfer_mean I w (fun i => E i j) (X j) (T j) (A j) (f j)
      (fun i => frequencies (Q j) (D i) (T j)) δ hw (ha j hj)
      (fun _ _ => filter_subset _ _) (fun i hi => he i hi j hj) hd
      (transfer_cover I w D (Q j) (T j) δ hw hd hp) hsum).trans ?_
    rw [mul_assoc (128*δ),mul_assoc (128*δ)]
    exact mul_le_mul_of_nonneg_left (cell_envelope _ _ _ _ C (ht j hj) (hc j hj))
      (by positivity)
  have hb : ∑ j ∈ J, e j ^ 2 ≤ 128 * δ * C := by
    apply (sum_le_sum hj).trans
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hL
  have hcs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) e
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  simp only [mul_sum]
  rw [sum_comm]
  exact hcs.trans ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg J.card)).trans_eq (by ring))

end Erdos432.Fourier

end

/-! ## Reduce -/

section

namespace Erdos432.Fourier
open Finset Erdos432.Large

def reduced (N b : ℕ) : ℕ × ℕ := (N / N.gcd b, b / N.gcd b)

private theorem reduce_spec {N b : ℕ} (hb : b < N) :
    0 < (reduced N b).1 ∧ (reduced N b).1 ∣ N ∧
    (reduced N b).2 < (reduced N b).1 ∧
    (reduced N b).1.Coprime (reduced N b).2 ∧
    (reduced N b).2 * N = b * (reduced N b).1 := by
  have hn : 0 < N := by omega
  have hg := Nat.gcd_pos_of_pos_left b hn
  have hm := Nat.div_mul_cancel (Nat.gcd_dvd_left N b)
  have hk := Nat.div_mul_cancel (Nat.gcd_dvd_right N b)
  refine ⟨Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) hg, ⟨_,hm.symm⟩,?_,
    Nat.coprime_div_gcd_div_gcd hg,?_⟩
  · have : b/N.gcd b * N.gcd b < N/N.gcd b * N.gcd b := by rwa [hk, hm]
    exact Nat.lt_of_mul_lt_mul_right this
  · dsimp only [reduced]
    calc
      _ = b/N.gcd b * (N/N.gcd b * N.gcd b) := by rw [hm]
      _ = b/N.gcd b * N.gcd b * (N/N.gcd b) := by ring
      _ = _ := by rw [hk]

noncomputable def pushWeight (N : ℕ) [NeZero N] (A : Finset ℕ) (w : ℕ → ℝ)
    (a : ZMod N) : ℝ := ∑ n ∈ A.filter (fun n : ℕ => (n : ZMod N) = a), w n

variable {N : ℕ} [NeZero N]

theorem ft_wave (A : Finset ℕ) (w : ℕ → ℝ) (b : ZMod N) :
    ‖ft (fun a => (pushWeight N A w a:ℂ)) b‖ =
      ‖waveW A (fun n => (w n : ℂ))
        (((reduced N b.val).2:ℝ)/(reduced N b.val).1)‖ := by
  have hs := reduce_spec b.val_lt
  have hv : ((reduced N b.val).2:ℝ)/(reduced N b.val).1 = (b.val:ℝ)/N := by
    apply (div_eq_div_iff (by exact_mod_cast hs.1.ne')
      (by exact_mod_cast (NeZero.ne N))).mpr
    exact_mod_cast hs.2.2.2.2
  rw [hv, ← norm_star (waveW ..)]
  apply congrArg norm
  simp only [ft, waveW, pushWeight, Complex.ofReal_sum, sum_mul, star_sum]
  rw [← sum_fiberwise A (fun n : ℕ => (n:ZMod N)) (fun n =>
    star ((w n:ℂ) * e (n * (b.val/(N:ℝ)))))]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro n hn
  rw [← (mem_filter.mp hn).2, star_mul, Complex.star_def, Complex.conj_ofReal,
      e_conj, mul_comm (e _)]
  have he : -(b * (n:ZMod N)) = ((-((b.val:ℤ) * n) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [he,ZMod.stdAddChar_coe,e]
  push_cast
  congr 2
  ring

private theorem reduced_inj {a b : ZMod N}
    (he : reduced N a.val = reduced N b.val) : a = b := by
  have ha := reduce_spec a.val_lt
  rw [he] at ha
  exact ZMod.val_injective _ (Nat.mul_right_cancel ha.1
    (ha.2.2.2.2.symm.trans (reduce_spec b.val_lt).2.2.2.2))

theorem ft_farey (Q D T : ℕ) [NeZero Q] [NeZero D] (hT : Q*D ≤ T)
    (A : Finset ℕ) (w : ℕ → ℝ) :
    (∑ b ∈ univ.filter (fun b : ZMod (Q*D) => ¬ D ∣ b.val),
      ‖ft (fun a => (pushWeight (Q*D) A w a:ℂ)) b‖^2) ≤
    ∑ z ∈ frequencies Q D T, ‖waveW A (fun n => (w n : ℂ)) ((z.2:ℝ)/z.1)‖^2 := by
  let S := univ.filter (fun b : ZMod (Q*D) => ¬ D ∣ b.val)
  let f := fun b : ZMod (Q*D) => reduced (Q*D) b.val
  have hi : S.image f ⊆ frequencies Q D T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have hn : 0 < Q*D := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := reduce_spec b.val_lt
    refine mem_filter.mpr ⟨mem_farey.mpr ⟨h₁,(Nat.le_of_dvd hn h₂).trans hT,h₃,h₄⟩,
      h₂,?_⟩
    rintro ⟨k,hk⟩
    apply (mem_filter.mp hb).2
    refine ⟨(f b).2*k,Nat.mul_right_cancel h₁ ?_⟩
    calc
      _ = (f b).2 * (Q*D) := h₅.symm
      _ = (f b).2 * ((f b).1*k*D) := by rw [← hk]
      _ = _ := by ring
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ × ℕ =>
    ‖waveW A (fun n => (w n : ℂ)) ((z.2:ℝ)/z.1)‖^2) hi (fun _ _ _ => sq_nonneg _))
  rw [sum_image (fun a _ b _ he => reduced_inj he)]
  simp only [ft_wave]
  exact le_rfl

end Erdos432.Fourier

end

/-! ## Replacement -/

section

namespace Erdos432.Fourier
open Finset Erdos432.Large

variable {Q D : ℕ} [NeZero Q] [NeZero D]

/-- Distance between the actual residue distribution and the distribution
that preserves the first coordinate and resamples the second among units. -/
noncomputable def distance (h : Q.Coprime D) (A : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  let v := pushWeight (Q*D) A f
  ∑ a, ‖(v a:ℂ) - (unitLift h v a:ℂ)‖

theorem distance_sq (h : Q.Coprime D) (T : ℕ) (hu : Q*D ≤ T)
    (A : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ a ∈ A, 0 ≤ f a) (ha : ∀ a ∈ A, a.Coprime D) :
    distance h A f ^ 2 ≤ ∑ z ∈ frequencies Q D T,
      ‖waveW A (fun a => (f a:ℂ)) ((z.2:ℝ)/z.1)‖^2 := by
  refine le_trans (unitLift_discrepancy h (pushWeight _ A f) ?_ ?_) (ft_farey Q D T hu A f)
  · intro a
    exact sum_nonneg fun n hn => hf n (mem_filter.mp hn).1
  intro a hx
  apply sum_eq_zero
  intro n hn
  obtain ⟨hm,rfl⟩ := mem_filter.mp hn
  exfalso
  apply hx
  rw [map_natCast]
  change (n:ZMod D).val.Coprime D
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, ZMod.isUnit_iff_coprime]
  exact ha n hm

/-- A simultaneous replacement bound. The law of D may be arbitrary and
can even have total mass less than one. The mass placed on multiples of
each prime is the only distributional hypothesis on this law. -/
theorem replace_cells {ι β : Type*} (I : Finset ι) (J : Finset β) (w : ι → ℝ)
    (X T q : β → ℕ) (d : ι → ℕ) [∀ j, NeZero (q j)] [∀ i, NeZero (d i)]
    (A : β → Finset ℕ) (f : β → ℕ → ℝ) (C δ : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hsum : ∑ i ∈ I, w i ≤ 1)
    (ha : ∀ j ∈ J, ∀ a ∈ A j, a ≤ X j)
    (ht : ∀ j ∈ J, (T j)^2 ≤ X j)
    (hc : ∀ j ∈ J, ∀ a ∈ A j, (X j:ℝ) * f j a ≤ C)
    (hn : ∀ j ∈ J, ∀ a ∈ A j, 0 ≤ f j a)
    (hL : (∑ j ∈ J, ∑ a ∈ A j, f j a) ≤ 1)
    (hC : 0 ≤ C) (hd : 0 ≤ δ)
    (hp : ∀ p : ℕ, p.Prime → (∑ i ∈ I.filter (fun i => p ∣ d i), w i) ≤ δ)
    (h : ∀ i j, (q j).Coprime (d i))
    (hu : ∀ i ∈ I, ∀ j ∈ J, q j * d i ≤ T j)
    (hv : ∀ i ∈ I, ∀ j ∈ J, ∀ a ∈ A j, a.Coprime (d i)) :
    (∑ i ∈ I, w i * ∑ j ∈ J, distance (h i j) (A j) (f j))^2 ≤
      128 * J.card * C * δ := by
  have he j (hj : j ∈ J) a (ha' : a ∈ A j) : ‖(f j a:ℂ)‖ = f j a := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn j hj a ha')]
  refine multicell_transfer I J w (fun i j => distance (h i j) (A j) (f j))
    X T q d A (fun j a => (f j a:ℂ)) C δ hw hsum ha ht ?_ ?_ hC hd hp ?_
  · intro j hj a ha'
    rw [he j hj a ha']
    exact hc j hj a ha'
  · exact le_trans (le_of_eq (sum_congr rfl fun j hj => sum_congr rfl (he j hj))) hL
  intro i hi j hj
  apply (distance_sq (h i j) _ (hu i hi j hj) _ _ (hn j hj) (hv i hi j hj)).trans
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

end Erdos432.Fourier

end

/-! ## Telescope -/

section

/-! Controlling a sequence of changes of law, allowing two freezing errors
per substitution and different finite residue spaces for different draws. -/
namespace Erdos432.Fourier
open Finset
variable {ι β : Type*}

theorem kernel_bound (I : Finset ι) (J : Finset β) {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ι → ℝ) (v u : ∀ i, β → α i → ℝ) (H : ∀ i, β → α i → ℂ)
    (K : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (hH : ∀ i ∈ I, ∀ j ∈ J, ∀ a, ‖H i j a‖ ≤ K) :
    ‖∑ i ∈ I, (w i:ℂ) * ∑ j ∈ J, ∑ a, ((v i j a-u i j a:ℝ):ℂ) * H i j a‖ ≤
      K * ∑ i ∈ I, w i * ∑ j ∈ J, ∑ a, |v i j a - u i j a| := by
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi),
    mul_left_comm K,mul_sum J]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hH i hi j hj a) (abs_nonneg _)

/-- The mean-square premise is supplied, for instance, by multicell_transfer.
Y' and Y'' are the frozen expressions before and after each change. -/
theorem freeze_telescope (n : ℕ) (Y Y' Y'' : ℕ → ℂ)
    (A B K ε L : ℝ) (hAK : 0 ≤ A*K)
    (I : Finset ι) (J : Finset β) (w : ι → ℝ) (E : ℕ → ι → β → ℝ)
    (hL : ∀ k < n, (∑ i ∈ I, w i * ∑ j ∈ J, E k i j)^2 ≤ L)
    (hf : ∀ k < n, ‖Y k - Y' k‖ ≤ B*K*ε)
    (hg : ∀ k < n, ‖Y'' k - Y (k+1)‖ ≤ B*K*ε)
    (hs : ∀ k < n, ‖Y' k - Y'' k‖ ≤ A*K*(∑ i ∈ I, w i * ∑ j ∈ J, E k i j)) :
    ‖Y 0 - Y n‖ ≤ (n:ℝ)*K*(2*B*ε + A*Real.sqrt L) := by
  have hstep (k : ℕ) (hk : k < n) :
      ‖Y k - Y (k+1)‖ ≤ K*(2*B*ε + A*Real.sqrt L) := by
    have hb : (∑ i ∈ I, w i * ∑ j ∈ J, E k i j) ≤ Real.sqrt L := by
      apply le_trans (le_abs_self _)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hL k hk)
    have hm := (hs k hk).trans (mul_le_mul_of_nonneg_left hb hAK)
    have ht := dist_triangle (Y k) (Y' k) (Y (k+1))
    have hu := dist_triangle (Y' k) (Y'' k) (Y (k+1))
    simp only [dist_eq_norm] at ht hu
    linarith only [hm,ht,hu,hf k hk,hg k hk]
  calc
    _ = ‖∑ k ∈ range n, (Y k - Y (k+1))‖ := by rw [sum_range_sub']
    _ ≤ ∑ k ∈ range n, K*(2*B*ε + A*Real.sqrt L) :=
      (norm_sum_le _ _).trans (sum_le_sum fun k hk => hstep k (mem_range.mp hk))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul, ← mul_assoc (n:ℝ) K]

end Erdos432.Fourier

end

#print axioms Erdos432.Fourier.replace_cells
#print axioms Erdos432.Fourier.freeze_telescope
#print axioms Erdos432.Fourier.prime_occurrence
#print axioms Erdos432.Fourier.spectator_bound
#print axioms Erdos432.Fourier.signed_local
#print axioms Erdos432.Fourier.half_coset_second
#print axioms Erdos432.Fourier.independent_pairs
#print axioms Erdos432.Large.full_large_sieve
#print axioms Erdos432.Large.sieve
#print axioms Erdos432.Large.force_balance
#print axioms Erdos432.Large.power_gap
#print axioms Erdos432.Leak.uniform_truncated
#print axioms Erdos432.Leak.tests_truncated
#print axioms Erdos432.Large.mirrors_card
#print axioms Erdos432.Large.reflected_step
#print axioms Erdos432.Large.energy_saving
#print axioms Erdos432.Large.truncation_decay
#print axioms Erdos432.Lower.divisor_moment
#print axioms Erdos432.Lower.l1_of_raw
#print axioms Erdos432.Split.quadratic_bound
#print axioms Erdos432.Popular.log_lower
#print axioms Erdos432.Large.front
#print axioms Erdos432.Large.obstruction
