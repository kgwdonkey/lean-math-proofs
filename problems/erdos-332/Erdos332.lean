/-
The declarations D_A, HasBoundedGaps and the requested type of erdos_332
are adapted from Google DeepMind, FormalConjectures/ErdosProblems/332.lean.
Copyright 2025 The Formal Conjectures Authors. Licensed under Apache 2.0.
See docs/LICENSE-FormalConjectures.txt and NOTICE.md.
The answer predicate and proofs below are supplied in this project.
-/

import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log

/-!
# A two-colour characterization of recurrent differences (Erdős problem 332)

https://www.erdosproblems.com/332

Main results in namespace Erdos332
* erdos_332 and erdos_332_iff give the requested implication and its converse.
* banach_iff states the characterization using real-valued upper Banach densities.
* exact_radius is a sharp inequality for finite windows.
* gaps_iff and gaps_sharp give a test on successive gaps and its optimality.
* universal_perturbation and perturbation_sharp describe stability limits.

All indexing starts at zero. No regularity or infinitude of A is assumed in
the colouring theorems. The file is independent of FormalConjecturesUtil.
-/

/-! ## 1. Recurring differences and the finite window bound -/

namespace Erdos332
open Set
open scoped Classical

noncomputable def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

def Covers (A : Set ℕ) (R : ℕ) : Prop :=
  ∀ z : ℤ, ∃ d ∈ D_A A, z - R ≤ d ∧ d ≤ z + R

/-- The shift t is eventually monochromatic on A, with colour b. -/
def Solid (A : Set ℕ) (c : ℕ → Bool) (b : Bool) (t : ℕ) : Prop :=
  ∃ N : ℕ, ∀ a ∈ A, N ≤ a → c (a + t) = b

noncomputable def mask (A : Set ℕ) (c : ℕ → Bool) (b : Bool) (u L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun j => Solid A c b (u + j))

noncomputable def score (A : Set ℕ) (c : ℕ → Bool) (u v L : ℕ) : ℕ :=
  (mask A c false u L).card + (mask A c true v L).card

/-- The two upper Banach densities have sum at most 1, in integer arithmetic.
The two windows are allowed to start in different places. -/
def Budget (A : Set ℕ) (c : ℕ → Bool) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ L ≥ N, ∀ u v : ℕ,
    k * score A c u v L ≤ (k + 1) * L

/-- Arbitrarily long solid runs of shifts for each of the two colours. -/
def BothThick (A : Set ℕ) (c : ℕ → Bool) : Prop :=
  ∀ b : Bool, ∀ L : ℕ, ∃ u : ℕ, ∀ i < L, Solid A c b (u + i)

variable {A : Set ℕ} {R : ℕ} {c : ℕ → Bool}

theorem recurrent_iff {d : ℤ} : d ∈ D_A A ↔
    ∀ N : ℕ, ∃ a ∈ A, ∃ b ∈ A, N ≤ a ∧ (a : ℤ) - b = d := by
  change Set.Infinite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d} ↔ _
  constructor
  · intro h N
    by_contra hn
    apply h
    apply ((Set.finite_le_nat N).image (fun a : ℕ => (a, ((a : ℤ) - d).toNat))).subset
    rintro ⟨a,b⟩ ⟨ha,hb,he⟩
    change (a : ℤ) - b = d at he
    have lt : a < N := Nat.lt_of_not_le fun le => hn ⟨a,ha,b,hb,le,he⟩
    exact ⟨a, lt.le, Prod.ext rfl (by simp only; omega)⟩
  · intro h hf
    obtain ⟨M, hM⟩ := (hf.image Prod.fst).bddAbove
    obtain ⟨a, ha, b, hb, hma, hab⟩ := h (M+1)
    have hle : a ≤ M := hM ⟨(a,b), ⟨ha,hb,hab⟩, rfl⟩
    omega

theorem recurrent_neg {d : ℤ} (h : d ∈ D_A A) : -d ∈ D_A A := by
  rw [recurrent_iff] at *
  intro N
  obtain ⟨a,ha,b,hb,hl,he⟩ := h (N+d.toNat)
  exact ⟨b,hb,a,ha,by omega,by omega⟩

theorem covers_iff_bounded : (∃ R : ℕ, Covers A R) ↔ HasBoundedGaps (D_A A) := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨2*r+1, by omega, fun z => ?_⟩
    obtain ⟨d,hd,hl,hr⟩ := h (z+r)
    exact ⟨d,hd,by omega,by omega⟩
  · rintro ⟨M,_,h⟩
    refine ⟨M, fun z => ?_⟩
    obtain ⟨d,hd,hl,hr⟩ := h z
    exact ⟨d,hd,by omega,by omega⟩

theorem no_collision {u v : ℕ} (h0 : Solid A c false u) (h1 : Solid A c true v) :
    (v : ℤ) - u ∉ D_A A := by
  obtain ⟨m,hm⟩ := h0
  obtain ⟨n,hn⟩ := h1
  intro h
  obtain ⟨a,ha,b,hb,hl,he⟩ := recurrent_iff.mp h (m+n+v)
  have hzero := hm a ha (by omega)
  have hone := hn b hb (by omega)
  rw [show a+u=b+v by omega, hone] at hzero
  contradiction

theorem score_bound (h : Covers A R) (c : ℕ → Bool) (u v L : ℕ) :
    score A c u v L ≤ L + R := by
  obtain ⟨d,hd,hl,hr⟩ := h ((v : ℤ) - u)
  let x := (d - v + u).toNat
  let y := ((v : ℤ) - u - d).toNat
  have hx : x ≤ R := by unfold x; omega
  have hy : y ≤ R := by unfold y; omega
  let S := mask A c false u L
  let T := mask A c true v L
  have dis : Disjoint (S.image (· + x)) (T.image (· + y)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hb
    apply no_collision (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    rw [show ((v+j : ℕ) : ℤ) - (u+i : ℕ) = d by unfold x y at he; omega]
    exact hd
  have sub : S.image (· + x) ∪ T.image (· + y) ⊆ Finset.range (L+R) := by
    intro a ha
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp ha with hS | hT
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_range,
      Finset.card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he),
      Finset.card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)] at hc
  exact hc

theorem budget_of_covers (h : Covers A R) (c : ℕ → Bool) : Budget A c := by
  intro k _
  refine ⟨k*R, fun L hL u v => ?_⟩
  calc
    _ ≤ k * (L+R) := Nat.mul_le_mul_left _ (score_bound h c u v L)
    _ ≤ (k+1) * L := by rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega

theorem full_count {b : Bool} {u L : ℕ} (h : ∀ i < L, Solid A c b (u+i)) :
    (mask A c b u L).card = L := by
  unfold mask
  rw [Finset.filter_true_of_mem (fun i hi => h i (Finset.mem_range.mp hi)), Finset.card_range]

theorem thick_breaks_budget (h : BothThick A c) : ¬ Budget A c := by
  intro hb
  obtain ⟨N,hn⟩ := hb 2 (by decide)
  obtain ⟨u,hu⟩ := h false (N+1)
  obtain ⟨v,hv⟩ := h true (N+1)
  have := hn (N+1) (by omega) u v
  unfold score at this
  rw [full_count hu, full_count hv] at this
  omega

end Erdos332

/-! ## 2. Simultaneous colouring and the exact covering radius -/

namespace Erdos332
open Set
open scoped Classical
variable {A : Set ℕ} {R : ℕ}

/-- Prescriptions may involve infinitely many shifts and colours. -/
def Compatible {β : Type} (A : Set ℕ) (P : ℕ → β → Prop) : Prop :=
  ∀ t b u e, P t b → P u e → b ≠ e → (u : ℤ) - t ∉ D_A A

def Grows (w : ℕ → ℕ) : Prop := ∀ n : ℕ, ∃ N, ∀ x ≥ N, n ≤ w x

theorem eventually_separate {t u : ℕ} (h : (u : ℤ) - t ∉ D_A A) :
    ∃ N : ℕ, ∀ a ∈ A, N ≤ a → ∀ b ∈ A, a+t ≠ b+u := by
  by_contra! hn
  apply h
  rw [recurrent_iff]
  intro N
  obtain ⟨a,ha,hl,b,hb,he⟩ := hn N
  exact ⟨a,ha,b,hb,hl,by omega⟩

theorem finite_threshold (t : ℕ) (p : ℕ → ℕ → Prop)
    (h : ∀ u, ∃ N : ℕ, ∀ a ≥ N, p u a) :
    ∃ N : ℕ, ∀ a ≥ N, ∀ u ≤ t, p u a := by
  induction t with
  | zero =>
    obtain ⟨N,hN⟩ := h 0
    exact ⟨N,fun a ha u hu => by rw [show u=0 by omega]; exact hN a ha⟩
  | succ t ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := h (t+1)
    refine ⟨N+M, fun a ha u hu => ?_⟩
    rcases Nat.eq_or_lt_of_le hu with he | hl
    · rw [he]; exact hM a (by omega)
    · exact hN a (by omega) u (by omega)

/-- Realise *all* compatible requests using the least currently eligible shift.
The ceiling w can grow arbitrarily slowly. -/
theorem paint {β : Type} (defaultColour : β) {P : ℕ → β → Prop} (hp : Compatible A P)
    {w : ℕ → ℕ} (hw : Grows w) :
    ∃ c : ℕ → β,
      (∀ t b, P t b → ∃ N : ℕ, ∀ a ∈ A, N ≤ a → c (a+t) = b) ∧
      (∀ x, c x ≠ defaultColour → ∃ t ≤ w x, ∃ a ∈ A, a+t=x) := by
  let active (x u : ℕ) := u ≤ w x ∧ (∃ a ∈ A, a+u=x) ∧ ∃ b, P u b
  let label (u : ℕ) := if h : ∃ b, P u b then Classical.choose h else defaultColour
  let c (x : ℕ) := if h : ∃ u, active x u then label (Nat.find h) else defaultColour
  refine ⟨c, ?_, ?_⟩
  · intro t b ht
    have base (u : ℕ) : ∃ N : ℕ, ∀ a ≥ N, a ∈ A → active (a+t) u → label u = b := by
      by_cases hex : ∃ e, P u e
      · have hu : P u (label u) := by
          simp only [label, dif_pos hex]
          exact Classical.choose_spec hex
        by_cases hb : b = label u
        · exact ⟨0, fun _ _ _ _ => hb.symm⟩
        obtain ⟨N,hN⟩ := eventually_separate (hp t b u (label u) ht hu hb)
        refine ⟨N,fun a ha hA hact => ?_⟩
        obtain ⟨y,hy,he⟩ := hact.2.1
        exact (hN a hA ha y hy he.symm).elim
      · exact ⟨0, fun _ _ _ h => (hex h.2.2).elim⟩
    obtain ⟨N,hN⟩ := finite_threshold t _ base
    obtain ⟨M,hM⟩ := hw t
    refine ⟨N+M,fun a hA ha => ?_⟩
    have hat : active (a+t) t := ⟨hM _ (by omega), ⟨a,hA,rfl⟩, b,ht⟩
    have ex : ∃ u, active (a+t) u := ⟨t,hat⟩
    simp only [c, dif_pos ex]
    exact hN a (by omega) _ (Nat.find_min' ex hat) hA (Nat.find_spec ex)
  · intro x hx
    by_cases h : ∃ u, active x u
    · exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2.1⟩
    · simp only [c, dif_neg h, ne_eq, not_true_eq_false] at hx

/-- Even a single pair of windows detects a missing radius exactly. -/
theorem exact_radius (A : Set ℕ) (R : ℕ) :
    Covers A R ↔ ∀ (c : ℕ → Bool) (u v L : ℕ), score A c u v L ≤ L+R := by
  refine ⟨fun h => score_bound h, ?_⟩
  intro h z
  by_contra nh
  let u := (-z).toNat
  let v := z.toNat
  let P (t : ℕ) (b : Bool) := (b=false ∧ u ≤ t ∧ t ≤ u+R) ∨ (b=true ∧ v ≤ t ∧ t ≤ v+R)
  have avoid {i j : ℕ} (h1 : u ≤ i ∧ i ≤ u+R) (h2 : v ≤ j ∧ j ≤ v+R) :
      (j : ℤ) - i ∉ D_A A := by
    unfold u at h1
    unfold v at h2
    exact fun hd => nh ⟨_,hd,by omega,by omega⟩
  have hp : Compatible A P := by
    intro i b j e hi hj ne
    rcases hi with ⟨rfl,hi⟩ | ⟨rfl,hi⟩ <;> rcases hj with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
    · exact (ne rfl).elim
    · exact avoid hi hj
    · intro hd
      apply avoid hj hi
      rw [show (i : ℤ) - j = -((j : ℤ)-i) by omega]
      exact recurrent_neg hd
    · exact (ne rfl).elim
  obtain ⟨c,hc,_⟩ := paint false hp (w := id) (fun n => ⟨n, fun _ h' => h'⟩)
  have h0 : ∀ i < R+1, Solid A c false (u+i) := fun i hi =>
    hc _ _ (.inl ⟨rfl, by omega, by omega⟩)
  have h1 : ∀ i < R+1, Solid A c true (v+i) := fun i hi =>
    hc _ _ (.inr ⟨rfl, by omega, by omega⟩)
  have bad := h c u v (R+1)
  unfold score at bad
  rw [full_count h0, full_count h1] at bad
  omega

end Erdos332

/-! ## 3. Density-zero support -/

/-!
# Zero density and slowly growing families of translates
-/
namespace Erdos332
open scoped Classical

/-- The proportion of members of B in the initial segment [0,X) tends to zero. -/
def Null (B : Set ℕ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ X ≥ N, k * ((Finset.range X).filter (fun x => x ∈ B)).card ≤ X

/-- Arbitrarily many translates with pairwise finite intersections force density zero. -/
theorem null_of_shifts {A : Set ℕ} (g : ℕ → ℕ)
    (hg : ∀ i j : ℕ, i < j → (g j : ℤ) - g i ∉ D_A A) : Null A := by
  have bound : ∀ p : ℕ × ℕ, ∃ M : ℕ, ∀ a ∈ A, ∀ b ∈ A, M ≤ a →
      a + g p.1 = b + g p.2 → p.1 = p.2 := by
    rintro ⟨i,j⟩
    by_cases hij : i = j
    · exact ⟨0, fun _ _ _ _ _ _ => hij⟩
    have h : (g j : ℤ) - g i ∉ D_A A := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hg _ _ hlt
      · intro hr
        apply hg _ _ hgt
        simpa only [neg_sub] using recurrent_neg hr
    rw [recurrent_iff] at h
    obtain ⟨M,hM⟩ := not_forall.mp h
    refine ⟨M, fun a ha b hb hm he => ?_⟩
    change a + g i = b + g j at he
    exact (hM ⟨a,ha,b,hb,hm,by omega⟩).elim
  choose N hN using bound
  intro k
  let I := Finset.range (2*k)
  let M := (I ×ˢ I).sup N
  let G := I.sup g
  refine ⟨2*k*M+G, fun X hX => ?_⟩
  let S := (Finset.range X).filter (fun a => a ∈ A)
  let T := S.filter (fun a => M ≤ a)
  have size : (I ×ˢ T).card ≤ (Finset.range (X+G)).card := by
    apply Finset.card_le_card_of_injOn (fun p => p.2 + g p.1)
    · intro p hp
      obtain ⟨hi,ha⟩ := Finset.mem_product.mp hp
      have hl := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hu : g p.1 ≤ G := Finset.le_sup hi
      exact Finset.mem_range.mpr (by omega)
    · rintro ⟨i,a⟩ hia ⟨j,b⟩ hjb he
      obtain ⟨hi,ha⟩ := Finset.mem_product.mp hia
      obtain ⟨hj,hb⟩ := Finset.mem_product.mp hjb
      have hm : N (i,j) ≤ M := Finset.le_sup (Finset.mem_product.mpr ⟨hi,hj⟩)
      have hij : i = j := hN (i,j) a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        (hm.trans (Finset.mem_filter.mp ha).2) he
      change a + g i = b + g j at he
      subst j
      exact Prod.ext rfl (Nat.add_right_cancel he)
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at size
  have sub : S ⊆ Finset.range M ∪ T := by
    intro a ha
    rcases lt_or_ge a M with hl | hr
    · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr hl))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨ha,hr⟩))
  have small := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at small
  have est := Nat.mul_le_mul_left (2*k) small
  rw [Nat.mul_add, Nat.mul_assoc 2 k S.card] at est
  change k * S.card ≤ X
  omega

/-- We can take a growing number of translates without losing density zero. -/
theorem thin_schedule {A : Set ℕ} (ha : Null A) :
    ∃ w : ℕ → ℕ, (∀ n : ℕ, ∃ N, ∀ x ≥ N, n ≤ w x) ∧
      Null {x : ℕ | ∃ t ≤ w x, ∃ a ∈ A, a + t = x} := by
  let S := fun X : ℕ => (Finset.range X).filter (fun x => x ∈ A)
  let P := fun x n : ℕ => ∀ X ≥ x, n * (n+1) * (S X).card ≤ X
  let w := fun x : ℕ => Nat.findGreatest (P x) x
  have mono : Monotone w := by
    intro x y h
    exact Nat.findGreatest_mono (fun n hn X hX => hn X (h.trans hX)) h
  have grow : ∀ n : ℕ, ∃ N, ∀ x ≥ N, n ≤ w x := by
    intro n
    obtain ⟨M,hM⟩ := ha (n * (n+1))
    refine ⟨M+n, fun x hx => Nat.le_findGreatest (by omega) ?_⟩
    exact fun X hX => hM X (by omega)
  refine ⟨w,grow,fun k => ?_⟩
  obtain ⟨N,hN⟩ := grow k
  refine ⟨N,fun X hX => ?_⟩
  let B := {x : ℕ | ∃ t ≤ w x, ∃ a ∈ A, a + t = x}
  let T := Finset.range (w X + 1) ×ˢ S X
  have sub : (Finset.range X).filter (fun x => x ∈ B) ⊆ T.image (fun p => p.2 + p.1) := by
    intro x hx
    obtain ⟨hx, t, ht, a, ha, he⟩ := Finset.mem_filter.mp hx
    have hl := Finset.mem_range.mp hx
    have hu := ht.trans (mono hl.le)
    refine Finset.mem_image.mpr ⟨(t,a), Finset.mem_product.mpr ⟨?_, ?_⟩, he⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hu)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show a < X by omega),ha⟩
  have size := (Finset.card_le_card sub).trans Finset.card_image_le
  unfold T at size
  rw [Finset.card_product, Finset.card_range] at size
  have good : P X (w X) :=
    Nat.findGreatest_spec (Nat.zero_le X) (show P X 0 by simp [P])
  have estimate := Nat.mul_le_mul (hN X hX) size
  rw [← Nat.mul_assoc] at estimate
  convert estimate.trans (good X le_rfl) using 4

end Erdos332

/-! ## 4. Sparse colourings and the main equivalence -/

namespace Erdos332
open Set
open scoped Classical
variable {A : Set ℕ}

theorem null_subset {B C : Set ℕ} (h : Null C) (sub : B ⊆ C) : Null B := by
  intro k
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun X hx => le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) (hN X hx)⟩
  intro a ha
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha,sub hb⟩

theorem far_hole (h : ¬ HasBoundedGaps (D_A A)) (B W : ℕ) :
    ∃ x : ℕ, B < x ∧ ∀ d ∈ D_A A, ¬ ((x : ℤ) - B ≤ d ∧ d ≤ (x : ℤ) + W) := by
  have nh : ¬ Covers A (2*B+W+1) :=
    fun hc => h (covers_iff_bounded.mp ⟨_,hc⟩)
  obtain ⟨z,hz⟩ := not_forall.mp nh
  by_cases hpos : 0 ≤ z
  · refine ⟨z.toNat+B+1, by omega, fun d hd hbad => ?_⟩
    exact hz ⟨d,hd,by omega,by omega⟩
  · refine ⟨(-z).toNat+B+1, by omega, fun d hd hbad => ?_⟩
    exact hz ⟨-d,recurrent_neg hd,by omega,by omega⟩

/-- Widths are supplied in advance. Every pair of different windows avoids
all recurring differences across the windows. -/
theorem separated_windows (h : ¬ HasBoundedGaps (D_A A)) (width : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧
      ∀ i j : ℕ, i < j → ∀ s ≤ width i, ∀ t ≤ width j,
        ((g j + t : ℕ) : ℤ) - (g i + s : ℕ) ∉ D_A A := by
  choose next hn avoid using far_hole h
  let g : ℕ → ℕ := Nat.rec 0 (fun n y => next (y+width n) (width (n+1)))
  have step (i : ℕ) : g i + width i < g (i+1) := hn _ _
  have mon : StrictMono (fun i => g i + width i) :=
    strictMono_nat_of_lt_succ fun i => (step i).trans_le (Nat.le_add_right _ _)
  refine ⟨g,strictMono_nat_of_lt_succ (fun i => (Nat.le_add_right _ _).trans_lt (step i)),?_⟩
  rintro i (_|j) hij s hs t ht hd
  · omega
  have hm : g i + width i ≤ g j + width j := mon.monotone (by omega)
  have ha : ∀ d ∈ D_A A, ¬ ((g (j+1) : ℤ) - (g j+width j : ℕ) ≤ d ∧
      d ≤ (g (j+1) : ℤ) + (width (j+1) : ℕ)) := avoid (g j+width j) (width (j+1))
  exact ha _ hd (by omega)

/-- In the unbounded case *any* list of internally compatible finite
words can be installed simultaneously, even with a density-zero support. -/
theorem universal_words (h : ¬ HasBoundedGaps (D_A A))
    {β : Type} (base : β) (width : ℕ → ℕ) (word : ℕ → ℕ → β)
    (ok : ∀ i s t : ℕ, s ≤ width i → t ≤ width i → word i s ≠ word i t →
        (t : ℤ) - s ∉ D_A A) :
    ∃ (g : ℕ → ℕ) (c : ℕ → β), StrictMono g ∧ Null {x : ℕ | c x ≠ base} ∧
      ∀ i s : ℕ, s ≤ width i → ∃ N : ℕ, ∀ a ∈ A, N ≤ a → c (a + (g i + s)) = word i s := by
  obtain ⟨g,hg,hsep⟩ := separated_windows h width
  have hA : Null A := null_of_shifts g (fun i j hij => by
    simpa only [Nat.add_zero] using hsep i j hij 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  obtain ⟨w,hw,hs⟩ := thin_schedule hA
  let P (t : ℕ) (b : β) := ∃ i s : ℕ, s ≤ width i ∧ t = g i + s ∧ b = word i s
  have hp : Compatible A P := by
    rintro _ _ _ _ ⟨i,s,hs,rfl,rfl⟩ ⟨j,t,ht,rfl,rfl⟩ ne hd
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hsep i j hij s hs t ht hd
    · subst j
      apply ok i s t hs ht ne
      rwa [show (t : ℤ) - s = ((g i+t : ℕ) : ℤ) - (g i+s : ℕ) by omega]
    · apply hsep j i hij t ht s hs
      simpa only [neg_sub] using recurrent_neg hd
  obtain ⟨c,hc,supp⟩ := paint base hp (w := w) hw
  exact ⟨g,c,hg,null_subset hs (fun x hx => supp x hx),
    fun i s hsi => hc _ _ ⟨i,s,hsi,rfl,rfl⟩⟩

theorem sparse_thick (h : ¬ HasBoundedGaps (D_A A)) :
    ∃ c : ℕ → Bool, Null {x : ℕ | c x = true} ∧ BothThick A c := by
  let word (i _ : ℕ) : Bool := decide (i%2=1)
  obtain ⟨g,c,_,hz,hc⟩ := universal_words h false id word (by
    intro i s t _ _ ne; exact (ne rfl).elim)
  refine ⟨c, null_subset hz ?_, ?_⟩
  · intro x hx
    change c x = true at hx
    change c x ≠ false
    rw [hx]
    decide
  · rintro (_|_) L
    · refine ⟨g (2*L), fun i hi => ?_⟩
      have he : word (2*L) i = false := by simp [word]
      simpa only [he] using hc (2*L) i (show i ≤ 2*L by omega)
    · refine ⟨g (2*L+1), fun i hi => ?_⟩
      have he : word (2*L+1) i = true := by simp [word, Nat.add_mod]
      simpa only [he] using hc (2*L+1) i (show i ≤ 2*L+1 by omega)

/-- The condition quantifies only over colourings whose true class has density zero. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∀ c : ℕ → Bool, Null {x : ℕ | c x = true} → Budget A c

/-- The exact direction requested in Formal Conjectures. -/
theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  intro hp
  by_contra h
  obtain ⟨c,hc,ht⟩ := sparse_thick h
  exact thick_breaks_budget ht (hp c hc)

/-- The condition is also necessary, for arbitrary sets A. -/
theorem erdos_332_iff (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  refine ⟨erdos_332 A,fun h c _ => ?_⟩
  obtain ⟨R,hR⟩ := covers_iff_bounded.mpr h
  exact budget_of_covers hR c

theorem unrestricted_iff (A : Set ℕ) :
    (∀ c : ℕ → Bool, Budget A c) ↔ HasBoundedGaps (D_A A) := by
  refine ⟨fun h => erdos_332 A (fun c _ => h c), fun h c => ?_⟩
  obtain ⟨R,hR⟩ := covers_iff_bounded.mpr h
  exact budget_of_covers hR c

theorem obstruction_iff (A : Set ℕ) :
    ¬ HasBoundedGaps (D_A A) ↔ ∃ c : ℕ → Bool, Null {x : ℕ | c x = true} ∧ BothThick A c := by
  refine ⟨sparse_thick,?_⟩
  rintro ⟨c,_,hc⟩ h
  exact thick_breaks_budget hc ((unrestricted_iff A).mpr h c)

end Erdos332

/-! ## 5. Real-valued upper Banach densities -/

namespace Erdos332
open Set
open scoped Classical

/-- Largest count of solid shifts in a length-L interval. -/
noncomputable def peak (A : Set ℕ) (c : ℕ → Bool) (b : Bool) (L : ℕ) : ℕ :=
  Nat.findGreatest (fun m => ∃ u, (mask A c b u L).card = m) L

/-- Standard infimum formula for the upper Banach density of the set of
solid shifts. The infimum is over positive lengths only. -/
noncomputable def upper (A : Set ℕ) (c : ℕ → Bool) (b : Bool) : ℝ :=
  sInf {r : ℝ | ∃ L : ℕ, 0 < L ∧ r = (peak A c b L : ℝ) / L}

variable {A : Set ℕ} {c : ℕ → Bool} {b : Bool} {L : ℕ}

theorem mask_bound (u : ℕ) : (mask A c b u L).card ≤ L := by
  unfold mask
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)

theorem peak_attained (A : Set ℕ) (c : ℕ → Bool) (b : Bool) (L : ℕ) :
    ∃ u, (mask A c b u L).card = peak A c b L := by
  unfold peak
  exact Nat.findGreatest_spec (P := fun m => ∃ u, (mask A c b u L).card = m) (mask_bound (A:=A) (c:=c) (b:=b) (L:=L) 0) ⟨0,rfl⟩

theorem peak_le (A : Set ℕ) (c : ℕ → Bool) (b : Bool) (L : ℕ) :
    peak A c b L ≤ L := by
  obtain ⟨u,hu⟩ := peak_attained A c b L
  rw [← hu]
  exact mask_bound u

theorem peak_eq_of_thick (h : BothThick A c) (b : Bool) (L : ℕ) :
    peak A c b L = L := by
  obtain ⟨u,hu⟩ := h b L
  refine le_antisymm (peak_le A c b L) ?_
  unfold peak
  exact Nat.le_findGreatest le_rfl ⟨u,full_count hu⟩

theorem upper_le_ratio (h : 0 < L) :
    upper A c b ≤ (peak A c b L : ℝ) / L := by
  refine csInf_le ?_ ⟨L,h,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨n,_,rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem upper_eq_of_thick (h : BothThick A c) (b : Bool) :
    upper A c b = 1 := by
  apply le_antisymm
  · have h1 := upper_le_ratio (A:=A) (c:=c) (b:=b) (L:=1) (by decide)
    simpa only [peak_eq_of_thick h, Nat.cast_one, div_one] using h1
  · refine le_csInf ⟨_,1,by decide,rfl⟩ ?_
    rintro _ ⟨n,hn,rfl⟩
    rw [peak_eq_of_thick h, div_self (ne_of_gt (Nat.cast_pos.mpr hn))]

theorem densities_le (h : HasBoundedGaps (D_A A)) (c : ℕ → Bool) :
    upper A c false + upper A c true ≤ 1 := by
  obtain ⟨R,hR⟩ := covers_iff_bounded.mpr h
  by_contra! hn
  let s := upper A c false + upper A c true
  have hs : 0 < s - 1 := sub_pos.mpr hn
  obtain ⟨L,hL⟩ := exists_nat_gt ((R : ℝ) / (s-1))
  have hp : (0 : ℝ) < L := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg R) hs.le) hL
  have hpos : 0 < L := Nat.cast_pos.mp hp
  obtain ⟨u,hu⟩ := peak_attained A c false L
  obtain ⟨v,hv⟩ := peak_attained A c true L
  have hf := score_bound hR c u v L
  unfold score at hf
  rw [hu,hv] at hf
  have hl : (peak A c false L : ℝ) + (peak A c true L : ℝ) ≤ (L : ℝ) + R := by
    exact_mod_cast hf
  have hle : s ≤ (peak A c false L : ℝ)/L + (peak A c true L : ℝ)/L :=
    add_le_add (upper_le_ratio hpos) (upper_le_ratio hpos)
  rw [← add_div, le_div_iff₀ hp] at hle
  rw [div_lt_iff₀ hs] at hL
  linarith only [hL,hl,hle]

/-- A dichotomy for the sum of the two upper Banach densities. A single
colouring with sparse blue support gives the value 2 in the negative case. -/
theorem banach_iff (A : Set ℕ) :
    HasBoundedGaps (D_A A) ↔ ∀ c : ℕ → Bool, Null {x : ℕ | c x = true} →
      upper A c false + upper A c true ≤ 1 := by
  refine ⟨fun h c _ => densities_le h c, ?_⟩
  intro hp
  by_contra hn
  obtain ⟨c,hc,ht⟩ := sparse_thick hn
  have hm := hp c hc
  rw [upper_eq_of_thick ht, upper_eq_of_thick ht] at hm
  linarith

theorem banach_all_iff (A : Set ℕ) :
    HasBoundedGaps (D_A A) ↔ ∀ c : ℕ → Bool,
      upper A c false + upper A c true ≤ 1 :=
  ⟨fun h => densities_le h,fun h => (banach_iff A).mpr (fun c _ => h c)⟩

end Erdos332

/-! ## 6. Original target and immediate consequences -/

namespace Erdos332
open Set
open scoped Classical

/-- Equivalent binary-colouring test using arbitrarily long monochromatic windows. A finite set
A fails it because both colour conditions then hold vacuously. -/
theorem qualitative_iff (A : Set ℕ) :
    HasBoundedGaps (D_A A) ↔
    ∀ c : ℕ → Bool, Null {x : ℕ | c x = true} →
      ¬ (∀ b : Bool, ∀ L : ℕ, ∃ u : ℕ, ∀ i < L, ∃ N : ℕ,
           ∀ a ∈ A, N ≤ a → c (a + (u+i)) = b) := by
  constructor
  · intro h c _ ht
    exact thick_breaks_budget ht ((unrestricted_iff A).mpr h c)
  · intro h
    by_contra hn
    obtain ⟨c,hc,ht⟩ := sparse_thick hn
    exact h c hc ht

/-- A positive upper natural density excludes the sparse obstruction. -/
theorem of_not_null {A : Set ℕ} (h : ¬ Null A) : HasBoundedGaps (D_A A) := by
  by_contra hn
  obtain ⟨g,_,hg⟩ := separated_windows hn (fun _ => 0)
  apply h
  exact null_of_shifts g (fun i j hij => by simpa only [Nat.add_zero] using hg i j hij 0 le_rfl 0 le_rfl)

/-- A check of the exact problem statement with the target expanded. -/
theorem original_target (A : Set ℕ)
    (h : ∀ c : ℕ → Bool, Null {x : ℕ | c x = true} →
         upper A c false + upper A c true ≤ 1) :
    ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } ∧
      z ≤ d ∧ d < z + (M : ℤ) :=
  (banach_iff A).mpr h

end Erdos332

/-! ## 7. Failure of countable test families -/

/-!
# No countable family of test colourings suffices
-/
namespace Erdos332
open scoped Classical

/-- Even testing the pointwise inequality with radius 0 on a fixed countable family
cannot guarantee any finite covering radius. -/
theorem countable_tests_fail (c : ℕ → ℕ → Bool) :
    ∃ A : Set ℕ, D_A A = {0} ∧ ¬ HasBoundedGaps (D_A A) ∧
      ∀ j u v L : ℕ, score A (c j) u v L ≤ L := by
  have common : ∀ j, ∃ b, ∀ N : ℕ, ∃ x ≥ N, c j x = b := by
    intro j
    by_cases h : ∀ N : ℕ, ∃ x ≥ N, c j x = false
    · exact ⟨false,h⟩
    obtain ⟨M,hM⟩ := not_forall.mp h
    refine ⟨true,fun N => ⟨M+N,by omega,?_⟩⟩
    cases e : c j (M+N) with
    | false => exact (hM ⟨M+N,by omega,e⟩).elim
    | true => rfl
  choose b hb using common
  have next : ∀ j t N : ℕ, ∃ x ≥ N, c j (x+t) = b j := by
    intro j t N
    obtain ⟨y,hy,he⟩ := hb j (N+t)
    exact ⟨y-t,by omega,by rwa [show y-t+t=y by omega]⟩
  choose f hf cf using next
  let p := fun n : ℕ => (Nat.unpair (Nat.unpair n).1)
  let a : ℕ → ℕ := Nat.rec 0 (fun n x => f (p n).1 (p n).2 (2*x+n+1))
  have growth : ∀ n : ℕ, 2*a n+n+1 ≤ a (n+1) :=
    fun n => hf (p n).1 (p n).2 _
  have mono : StrictMono a :=
    strictMono_nat_of_lt_succ (fun n => by have := growth n; omega)
  have step : ∀ i j : ℕ, i < j → 2*a i ≤ a j := by
    intro i j h
    have := (growth i).trans (mono.monotone h)
    omega
  let A := Set.range a
  have single : D_A A = {0} := by
    ext d
    rw [Set.mem_singleton_iff, recurrent_iff]
    constructor
    · intro h
      obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,hl,he⟩ := h (2*d.natAbs+1)
      rcases lt_trichotomy i j with hij | rfl | hji
      · have := step i j hij
        omega
      · omega
      · have := step j i hji
        omega
    · rintro rfl n
      have := growth n
      exact ⟨a (n+1),⟨n+1,rfl⟩,a (n+1),⟨n+1,rfl⟩,by omega,by omega⟩
  refine ⟨A,single,?_,?_⟩
  · rw [single]
    rintro ⟨M,_,h⟩
    obtain ⟨d,hd,hl,_⟩ := h 1
    rw [Set.mem_singleton_iff] at hd
    omega
  have forced : ∀ j t col, Solid A (c j) col t → col = b j := by
    rintro j t col ⟨N,hN⟩
    let n := Nat.pair (Nat.pair j t) N
    have hn : N ≤ n := Nat.right_le_pair _ _
    have hl := growth n
    have ha := hN (a (n+1)) ⟨n+1,rfl⟩ (by omega)
    have hc : c (p n).1 (a (n+1)+(p n).2) = b (p n).1 := cf _ _ _
    rw [show p n = (j,t) by simp [p,n]] at hc
    exact ha.symm.trans hc
  intro j u v L
  unfold score mask
  rw [← Finset.card_union_of_disjoint]
  · have sub : ∀ a b,
        (Finset.range L).filter a ∪ (Finset.range L).filter b ⊆ Finset.range L :=
      fun _ _ => Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact (Finset.card_le_card (sub _ _)).trans (Finset.card_range _).le
  · rw [Finset.disjoint_left]
    intro i hi hj
    have h0 := forced j _ _ (Finset.mem_filter.mp hi).2
    have h1 := forced j _ _ (Finset.mem_filter.mp hj).2
    exact Bool.false_ne_true (h0.trans h1.symm)

end Erdos332

/-! ## 8. A criterion using successive gaps -/

namespace Erdos332

open Set

/-- The successive gaps in the increasing enumeration of a set. -/
def gap (a : ℕ → ℕ) (i : ℕ) : ℕ := a (i + 1) - a i

/-- Any recurring positive difference forces arbitrarily late small gaps. -/
theorem recurring_gap_necessary (a : ℕ → ℕ) (ha : StrictMono a)
    (h : HasBoundedGaps (D_A (Set.range a))) :
    ∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, gap a i ≤ K := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨d, hd, hpos, _⟩ := h 1
  let P : Set (ℕ × ℕ) :=
    {p | p.1 ∈ Set.range a ∧ p.2 ∈ Set.range a ∧ (p.1 : ℤ) - p.2 = d}
  have hi : P.Infinite := hd
  have hj : Set.InjOn Prod.snd P := by
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    have hxy : (x : ℤ) - y = d := hx.2.2
    have huv : (u : ℤ) - v = d := hu.2.2
    change y = v at he
    exact Prod.ext (show x = u by omega) he
  refine ⟨d.toNat, fun N => ?_⟩
  obtain ⟨_, ⟨⟨x,y⟩, hp, rfl⟩, hgt⟩ := (hi.image hj).exists_gt (a N)
  change x ∈ Set.range a ∧ y ∈ Set.range a ∧ (x : ℤ) - y = d at hp
  change a N < y at hgt
  obtain ⟨⟨j, rfl⟩, ⟨i, rfl⟩, hdij⟩ := hp
  have hNi := ha.lt_iff_lt.mp hgt
  have hij : i < j := ha.lt_iff_lt.mp (by omega)
  have hle := ha.monotone (show i + 1 ≤ j by omega)
  refine ⟨i, hNi.le, ?_⟩
  unfold gap
  omega

/-- A bounded positive jump cannot skip an interval wider than that bound. -/
private lemma cross_up (g : ℕ → ℕ) (C : ℕ) (h : ∀ i, g (i + 1) ≤ g i + C)
    {A B T : ℕ} (hA : g A ≤ T) (hAB : A ≤ B) (hB : T ≤ g B) :
    ∃ i ≥ A, T ≤ g i ∧ g i ≤ T + C := by
  have hw : ∃ i, A ≤ i ∧ T ≤ g i := ⟨B, hAB, hB⟩
  let i := Nat.find hw
  have hi : A ≤ i ∧ T ≤ g i := Nat.find_spec hw
  refine ⟨i, hi.1, hi.2, ?_⟩
  by_cases he : i = A
  · rw [he]
    omega
  have hprev := Nat.find_min hw (show i - 1 < i by omega)
  have hj := h (i - 1)
  rw [Nat.sub_add_cancel (by omega)] at hj
  omega

/-- A bounded negative jump gives the same conclusion in the other direction. -/
private lemma cross_down (g : ℕ → ℕ) (C : ℕ) (h : ∀ i, g i ≤ g (i + 1) + C)
    {A B T : ℕ} (hA : T ≤ g A) (hAB : A ≤ B) (hB : g B ≤ T) :
    ∃ i ≥ A, T ≤ g i ∧ g i ≤ T + C := by
  have hw : ∃ i, A ≤ i ∧ g i ≤ T := ⟨B, hAB, hB⟩
  let i := Nat.find hw
  have hi : A ≤ i ∧ g i ≤ T := Nat.find_spec hw
  by_cases he : i = A
  · have hv : g A ≤ T := he ▸ hi.2
    exact ⟨A, le_rfl, hA, by omega⟩
  have hprev := Nat.find_min hw (show i - 1 < i by omega)
  have hj := h (i - 1)
  rw [Nat.sub_add_cancel (by omega)] at hj
  exact ⟨i - 1, by omega, by omega, by omega⟩

/-- Repeated visits to a bounded window, with arbitrarily large endpoints,
yield a fixed difference occurring infinitely often inside that window. -/
private lemma window_recurrence (A : Set ℕ) (R : ℕ)
    (h : ∀ t N : ℕ, ∃ x ∈ A, ∃ y ∈ A,
      N ≤ x ∧ N ≤ y ∧ y + t ≤ x ∧ x ≤ y + t + R) :
    HasBoundedGaps (D_A A) := by
  classical
  refine ⟨R+1, by omega, fun z => ?_⟩
  let P (d : ℤ) : Set (ℕ × ℕ) :=
    {p | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d}
  let J := Set.Icc z (z + R)
  by_contra hc
  have hf (d : ℤ) (hd : d ∈ J) : (P d).Finite := by
    apply Set.not_infinite.mp
    intro hi
    exact hc ⟨d, hi, hd.1, by have := hd.2; omega⟩
  obtain ⟨N, hN⟩ := (((Set.finite_Icc z (z+R)).biUnion hf).image Prod.fst).bddAbove
  have forbid (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hN' : N < x)
      (h₁ : z ≤ (x : ℤ) - y) (h₂ : (x : ℤ) - y ≤ z + R) : False := by
    apply Nat.not_le.mpr hN'
    apply hN
    refine ⟨(x,y), ?_, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨(x : ℤ) - y, ⟨h₁, h₂⟩, hx, hy, rfl⟩
  by_cases hp : 0 ≤ z
  · obtain ⟨x,hx,y,hy,h₁,_,h₂,h₃⟩ := h z.toNat (N+1)
    exact forbid x y hx hy (by omega) (by omega) (by omega)
  by_cases hn : z + R < 0
  · obtain ⟨x,hx,y,hy,_,h₁,h₂,h₃⟩ := h (-z-R).toNat (N+1)
    exact forbid y x hy hx (by omega) (by omega) (by omega)
  obtain ⟨x,hx,_,_,h₁,_⟩ := h 0 (N+1)
  exact forbid x x hx hx (by omega) (by omega) (by omega)

/-- With a uniform bound on upward or on downward jumps of the gap sequence,
a recurring bounded gap is necessary and sufficient for the set of recurrent
differences to be syndetic. No positive density assumption is needed. -/
theorem gaps_iff (a : ℕ → ℕ) (ha : StrictMono a)
    (h : (∃ C, ∀ i, gap a (i+1) ≤ gap a i + C) ∨
         (∃ C, ∀ i, gap a i ≤ gap a (i+1) + C)) :
    HasBoundedGaps (D_A (Set.range a)) ↔
      ∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, gap a i ≤ K := by
  refine ⟨recurring_gap_necessary a ha, ?_⟩
  rintro ⟨K,hK⟩
  by_cases hb : ∃ B, ∀ i, gap a i ≤ B
  · obtain ⟨B,hB⟩ := hb
    refine window_recurrence _ B ?_
    intro t N
    have hN : N ≤ a N := ha.id_le N
    let f (j : ℕ) := a (N + j)
    have hstep (j : ℕ) : f (j+1) ≤ f j + B := by
      unfold f
      rw [← Nat.add_assoc]
      have hh := hB (N+j)
      unfold gap at hh
      omega
    have h0 : f 0 = a N := rfl
    have hlast : a N + t ≤ f (a N + t) :=
      le_trans (Nat.le_add_left _ _) (ha.id_le _)
    obtain ⟨j,_,hlo,hhi⟩ :=
      cross_up f B hstep (show f 0 ≤ a N + t by omega) (Nat.zero_le _) hlast
    exact ⟨f j, ⟨N + j,rfl⟩, a N, ⟨N,rfl⟩, by omega, hN, hlo, hhi⟩
  have hu (T N : ℕ) : ∃ i ≥ N, T ≤ gap a i := by
    by_contra hnone
    apply hb
    refine ⟨a N + T, fun i => ?_⟩
    by_cases hi : i < N
    · have hh := ha.monotone (show i + 1 ≤ N by omega)
      unfold gap
      omega
    · have hh : ¬T ≤ gap a i := fun hT => hnone ⟨i, by omega, hT⟩
      omega
  obtain ⟨C,hC⟩ : ∃ C, ∀ T ≥ K, ∀ N, ∃ i ≥ N, T ≤ gap a i ∧ gap a i ≤ T + C := by
    rcases h with ⟨C,hc⟩ | ⟨C,hc⟩
    · refine ⟨C, fun T hT N => ?_⟩
      obtain ⟨i,hi,h₁⟩ := hK N
      obtain ⟨j,hj,h₂⟩ := hu T i
      obtain ⟨l,hl,h₃⟩ := cross_up (gap a) C hc (h₁.trans hT) hj h₂
      exact ⟨l,hi.trans hl,h₃⟩
    · refine ⟨C, fun T hT N => ?_⟩
      obtain ⟨i,hi,h₁⟩ := hu T N
      obtain ⟨j,hj,h₂⟩ := hK i
      obtain ⟨l,hl,h₃⟩ := cross_down (gap a) C hc h₁ hj (h₂.trans hT)
      exact ⟨l,hi.trans hl,h₃⟩
  refine window_recurrence _ (K+C) ?_
  intro t N
  obtain ⟨i,hi,h₁,h₂⟩ := hC (K+t) (by omega) N
  have hn : i ≤ a i := ha.id_le i
  have hi1 : a i < a (i+1) := ha (Nat.lt_succ_self i)
  unfold gap at h₁ h₂
  exact ⟨a (i+1), ⟨i+1,rfl⟩, a i, ⟨i,rfl⟩, by omega, by omega, by omega, by omega⟩

end Erdos332

/-! ## 9. Sharpness of the restrictions on gaps -/

/-!
# Sharpness of the one-sided jump condition

For a nondecreasing unbounded allowance H, take w(k) with H(w(k)) ≥ k.
At stage k the gaps b(i) increase to successive multiples of k+1. The
stage is long enough to leave k consecutive positive integers out of all
differences of the prefix sums. Subsequent stages cannot fill this window.
Concatenating progressively longer initial segments of b gives recurrent
unit gaps, while differences crossing a block boundary tend to infinity.
-/

namespace Erdos332
namespace Sharp

def pref (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pref b i + b i

theorem inc {b : ℕ → ℕ} (hb : ∀ i, i < b i) : StrictMono (pref b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [pref]
  have := hb i
  omega

/-- An upper bound on b, obtained by allowing the step at i to be i+1. -/
def budget : ℕ → ℕ
  | 0 => 1
  | i+1 => budget i + (i+1)

/-- Stage k lasts long enough to secure its missing interval and to make the next step legal. -/
def stage (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let s := stage w i + 1
    let j := pref budget s + 3*(i+1)
    pref budget (j+1) + j + s + w (i+2)

theorem stage_incr (w : ℕ → ℕ) : StrictMono (stage w) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [stage]
  omega

theorem exists_step (w : ℕ → ℕ) (i : ℕ) : ∃ k, i < stage w (k+1) :=
  ⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((stage_incr w).id_le _)⟩

/-- The chosen increment bound throughout stage k is k+1. -/
def step (w : ℕ → ℕ) (i : ℕ) : ℕ := Nat.find (exists_step w i) + 1

theorem step_bounds (w : ℕ → ℕ) (i : ℕ) :
    0 < step w i ∧ step w i ≤ i + 1 ∧
    stage w (step w i - 1) ≤ i ∧ i < stage w (step w i) := by
  let k := Nat.find (exists_step w i)
  have hk : i < stage w (k+1) := Nat.find_spec (exists_step w i)
  have hlo : stage w k ≤ i := by
    by_cases hz : k = 0
    · simp [hz, stage]
    have hi := Nat.find_min (exists_step w i) (show k - 1 < k by omega)
    rw [Nat.sub_add_cancel (by omega)] at hi
    omega
  have hle : k ≤ i := le_trans ((stage_incr w).id_le k) hlo
  exact ⟨Nat.succ_pos _, Nat.succ_le_succ hle, hlo, hk⟩

/-- Each new gap is the first multiple of the current step above its predecessor. -/
def b (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => step w i * (b w i / step w i + 1)

theorem b_step (w : ℕ → ℕ) (i : ℕ) :
    b w i < b w (i+1) ∧ b w (i+1) ≤ b w i + step w i := by
  rw [b]
  refine ⟨Nat.lt_mul_div_succ _ (step_bounds w i).1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem b_bounds (w : ℕ → ℕ) (i : ℕ) : i < b w i ∧ b w i ≤ budget i := by
  induction i with
  | zero => simp [b, budget]
  | succ i ih =>
    rw [budget]
    have := b_step w i
    have := (step_bounds w i).2.1
    omega

theorem pref_bound (w : ℕ → ℕ) (i : ℕ) : pref (b w) i ≤ pref budget i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [pref, pref]
    exact Nat.add_le_add ih (b_bounds w i).2

/-- Differences internal to a stage are multiples of the stage step. -/
theorem divis (w : ℕ → ℕ) (k u v : ℕ) (hu : stage w k + 1 ≤ u)
    (hv : v ≤ stage w (k+1)) (huv : u ≤ v) :
    k + 1 ∣ pref (b w) v - pref (b w) u := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    have hdiv : k+1 ∣ b w v := by
      have hvp : 0 < v := by omega
      obtain ⟨hp,_,hl,hr⟩ := step_bounds w (v - 1)
      have he : step w (v - 1) = k+1 := by
        have := (stage_incr w).lt_iff_lt.mp (show stage w (step w (v - 1) - 1) <
            stage w (k+1) by omega)
        have := (stage_incr w).lt_iff_lt.mp (show stage w k < stage w (step w (v - 1))
            by omega)
        omega
      nth_rw 1 [← Nat.sub_add_cancel hvp]
      rw [b, he]
      exact dvd_mul_right _ _
    have hm := (inc (fun i => (b_bounds w i).1)).monotone huv
    rw [pref, Nat.add_comm (pref (b w) v), Nat.add_sub_assoc hm]
    exact Nat.dvd_add hdiv (ih (by omega))

/-- Each stage produces a permanent interval [m, m+k) missing from the differences. -/
theorem holes (w : ℕ → ℕ) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ u v, pref (b w) u + m ≤ pref (b w) v →
      pref (b w) u + m + k ≤ pref (b w) v := by
  let s := stage w k + 1
  let j := pref budget s + 3*(k+1)
  let B := pref (b w)
  let d := (k+1) * (B j / (k+1) + 1)
  have hd : B j < d := Nat.lt_mul_div_succ _ (by omega)
  have hd' : d ≤ B j + (k+1) := by
    unfold d
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hst : stage w (k+1) = pref budget (j+1) + j + s + w (k+2) := by
    rw [stage]
  have hB : StrictMono B := inc (fun i => (b_bounds w i).1)
  have hBs : B s + 2*(k+1) ≤ j := by
    have h₁ : B s ≤ pref budget s := pref_bound w s
    unfold j
    omega
  have hBj : B j ≤ pref budget (j+1) :=
    le_trans (hB.monotone (Nat.le_succ j)) (pref_bound w (j+1))
  -- The interval fits strictly between B(j) and B(j+1) - B(s).
  have hlim : B s + (d+1) + k ≤ B (j+1) := by
    have hh : B (j+1) = B j + b w j := rfl
    have := (b_bounds w j).1
    omega
  refine ⟨d+1, by omega, fun u v h => ?_⟩
  change B u + (d+1) ≤ B v at h
  change B u + (d+1) + k ≤ B v
  have huv : u < v := hB.lt_iff_lt.mp (by omega)
  have hjv : j < v := hB.lt_iff_lt.mp (by omega)
  -- If u precedes this stage, its difference cannot land in that interval.
  by_cases hs : u < s
  · have h₁ := hB.monotone hs.le
    have h₂ := hB.monotone (show j + 1 ≤ v from hjv)
    omega
  -- Within the stage, use divisibility. After it, the final gap alone is large.
  by_cases hv : v ≤ stage w (k+1)
  · have hdv : k+1 ∣ B v - B u := divis w k u v (by omega) hv huv.le
    have hdvd : k+1 ∣ d := dvd_mul_right _ _
    have := Nat.le_of_dvd (show 0 < B v - B u - d by omega) (Nat.dvd_sub hdv hdvd)
    omega
  · have h₁ := hB.monotone (show u ≤ v - 1 by omega)
    have h₂ := (b_bounds w (v-1)).1
    have h₃ : B v = B (v-1) + b w (v-1) := by
      have he : v - 1 + 1 = v := Nat.sub_add_cancel (by omega)
      exact congrArg B he.symm
    omega

theorem controlled (H w : ℕ → ℕ) (hm : Monotone H) (hp : 1 ≤ H 1)
    (hw : ∀ k, k ≤ H (w k)) (i : ℕ) :
    b w (i+1) ≤ b w i + H (b w i) := by
  apply le_trans (b_step w i).2
  apply Nat.add_le_add_left
  obtain ⟨h₁,_,h₂,_⟩ := step_bounds w i
  have hi := (b_bounds w i).1
  by_cases hc : step w i = 1
  · rw [hc]
    exact hp.trans (hm (by omega))
  have h₃ : w (step w i) ≤ i := by
    let j := step w i - 2
    have he : step w i - 1 = j+1 := by omega
    have hr : step w i = j+2 := by omega
    rw [he, stage] at h₂
    rw [hr]
    omega
  exact (hw _).trans (hm (by omega))

/-- Successive blocks have lengths 1, 2, 4, ... . Within each block we count
from zero to the last index, or backwards if `rev` is true. -/
def idx (rev : Bool) (i : ℕ) : ℕ :=
  let p := 2 ^ Nat.log 2 (i+1)
  if rev then 2*p - (i+2) else i+1-p

theorem next (rev : Bool) (i : ℕ) :
    (if rev then idx rev i = idx rev (i+1)+1 else idx rev (i+1) = idx rev i+1) ∨
    (if rev then idx rev i = 0 ∧ i ≤ 2 * idx rev (i+1)
       else idx rev (i+1) = 0 ∧ i ≤ 2 * idx rev i) := by
  let L := Nat.log 2 (i+1)
  have h₁ : 2 ^ L ≤ i+1 := Nat.pow_log_le_self 2 (by omega)
  have h₂ : i+1 < 2 ^ (L+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases h : i+1+1 < 2 ^ (L+1)
  · have he := Nat.log_eq_of_pow_le_of_lt_pow (show 2 ^ L ≤ i+1+1 by omega) h
    left
    rw [pow_succ] at h
    cases rev <;> simp only [idx, he, Bool.false_eq_true, ↓reduceIte] <;>
      unfold L at * <;> omega
  · have he : i+1+1 = 2 ^ (L+1) := by omega
    have hg : Nat.log 2 (i+1+1) = L+1 := by
      rw [he, Nat.log_pow (by decide)]
    right
    rw [pow_succ] at he
    cases rev <;> simp only [idx, hg, Bool.false_eq_true, ↓reduceIte, pow_succ] <;>
      unfold L at * <;> omega

theorem zeros (rev : Bool) (N : ℕ) : ∃ i ≥ N, idx rev i = 0 := by
  have hn : N < 2^N := Nat.lt_two_pow_self
  cases rev
  · refine ⟨2^N - 1, by omega, ?_⟩
    have he : 2^N-1+1 = 2^N := by omega
    simp [idx, he, Nat.log_pow (by decide : 1 < 2)]
  · refine ⟨2^(N+1) - 2, ?_, ?_⟩
    · rw [pow_succ]; omega
    have he : Nat.log 2 (2^(N+1)-2+1) = N :=
      Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    simp only [idx, he, ↓reduceIte]
    rw [pow_succ]
    omega

def block (w : ℕ → ℕ) (rev : Bool) := pref (fun i => b w (idx rev i))

theorem block_strict (w : ℕ → ℕ) (rev : Bool) : StrictMono (block w rev) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold block
  rw [pref]
  have := (b_bounds w (idx rev i)).1
  omega

theorem block_diff (w : ℕ → ℕ) (rev : Bool) (i : ℕ) :
    block w rev (i+1) = block w rev i + b w (idx rev i) := rfl

/-- Every short difference sufficiently far along the concatenated sequence
is a difference of two prefix sums. Crossing a block boundary would be too costly. -/
theorem localize (w : ℕ → ℕ) (rev : Bool) (L u v : ℕ) (hu : 2*L ≤ u)
    (huv : u ≤ v) (hs : block w rev (v+1) ≤ block w rev u + L) :
    block w rev (v+1) + pref (b w) (if rev then idx rev v else idx rev u) =
    block w rev u + pref (b w) ((if rev then idx rev u else idx rev v)+1) := by
  induction v, huv using Nat.le_induction with
  | base =>
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [pref, block_diff] <;>
    omega
  | succ v huv ih =>
    have hA := (block_strict w rev).monotone
    have h₁ := hA huv
    have h₂ := hA (Nat.le_succ (v+1))
    specialize ih (h₂.trans hs)
    have e₁ := block_diff w rev v
    have e₂ := block_diff w rev (v+1)
    have i₁ := (b_bounds w (idx rev v)).1
    have i₂ := (b_bounds w (idx rev (v+1))).1
    rcases next rev v with h | h
    · cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte] at h ih ⊢
        rw [pref]
        rw [h] at e₂ ⊢
        omega
      · simp only [↓reduceIte] at h ih ⊢
        rw [h, pref] at ih
        omega
    · cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega

theorem block_not_syndetic (w : ℕ → ℕ) (rev : Bool) :
    ¬ HasBoundedGaps (D_A (Set.range (block w rev))) := by
  rintro ⟨k,hk,hw⟩
  obtain ⟨m,hm,hh⟩ := holes w k
  obtain ⟨d,hd,hlo,hhi⟩ := hw m
  let A := block w rev
  let P : Set (ℕ × ℕ) :=
    {p | p.1 ∈ Set.range A ∧ p.2 ∈ Set.range A ∧ (p.1 : ℤ) - p.2 = d}
  have hi : P.Infinite := hd
  have hj : Set.InjOn Prod.snd P := by
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    have hxy : (x : ℤ) - y = d := hx.2.2
    have huv : (u : ℤ) - v = d := hu.2.2
    change y = v at he
    exact Prod.ext (show x = u by omega) he
  obtain ⟨_, ⟨⟨x,y⟩, hp, rfl⟩, hgt⟩ := (hi.image hj).exists_gt (A (2*(m+k)))
  change x ∈ Set.range A ∧ y ∈ Set.range A ∧ (x : ℤ) - y = d at hp
  change A (2*(m+k)) < y at hgt
  obtain ⟨⟨v,rfl⟩, ⟨u,rfl⟩, he⟩ := hp
  have hA : StrictMono A := block_strict w rev
  have hu := hA.lt_iff_lt.mp hgt
  have huv : u < v := hA.lt_iff_lt.mp (by omega)
  cases v with
  | zero => omega
  | succ v =>
    unfold A at he
    have ht := localize w rev (m+k) u v (by omega) (by omega) (by omega)
    have := hh (if rev then idx rev v else idx rev u)
      ((if rev then idx rev u else idx rev v)+1) (by omega)
    omega

theorem jumps (H w : ℕ → ℕ) (hm : Monotone H) (hp : 1 ≤ H 1)
    (hw : ∀ k, k ≤ H (w k)) (rev : Bool) (i : ℕ) :
    let g := gap (block w rev)
    if rev then g i ≤ g (i+1) + H (g (i+1)) else g (i+1) ≤ g i + H (g i) := by
  have he (n : ℕ) : gap (block w rev) n = b w (idx rev n) := by
    unfold gap
    rw [block_diff, Nat.add_sub_cancel_left]
  dsimp only
  rw [he, he]
  rcases next rev i with h | h
  · cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [h]
      exact controlled H w hm hp hw _
    · simp only [↓reduceIte] at h ⊢
      rw [h]
      exact controlled H w hm hp hw _
  · have h₁ := (b_bounds w (idx rev i)).1
    have h₂ := (b_bounds w (idx rev (i+1))).1
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      rw [h.1, b] <;> omega

end Sharp

/-- For every positive nondecreasing unbounded allowed jump function H,
one can have infinitely many unit gaps and still fail syndeticity.
Take rev = false to constrain upward jumps and rev = true for downward jumps. -/
theorem gaps_sharp (H : ℕ → ℕ) (hm : Monotone H) (hp : 1 ≤ H 1)
    (hu : ∀ k, ∃ t, k ≤ H t) (rev : Bool) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i, if rev then gap a i ≤ gap a (i+1) + H (gap a (i+1))
       else gap a (i+1) ≤ gap a i + H (gap a i)) ∧
      (∀ N : ℕ, ∃ i ≥ N, gap a i = 1) ∧
      ¬ HasBoundedGaps (D_A (Set.range a)) := by
  let w (k : ℕ) := Nat.find (hu k)
  have hw (k : ℕ) : k ≤ H (w k) := Nat.find_spec (hu k)
  refine ⟨Sharp.block w rev, Sharp.block_strict w rev, Sharp.jumps H w hm hp hw rev,
    ?_, Sharp.block_not_syndetic w rev⟩
  intro N
  obtain ⟨i,hi,he⟩ := Sharp.zeros rev N
  refine ⟨i,hi,?_⟩
  unfold gap
  rw [Sharp.block_diff, Nat.add_sub_cancel_left, he, Sharp.b]

end Erdos332

/-! ## 10. The exact jump threshold -/

namespace Erdos332
open Set
/-- The best possible one-sided growth principle for positive nondecreasing
allowances. A bounded jump allowance is equivalent to a universal guarantee.
The sequence need only have bounded gaps infinitely often. -/
theorem jump_threshold (H : ℕ → ℕ) (hm : Monotone H) (hp : 1 ≤ H 1) (rev : Bool) :
    (∃ C : ℕ, ∀ t, H t ≤ C) ↔
    ∀ a : ℕ → ℕ, StrictMono a →
      (∀ i, if rev then gap a i ≤ gap a (i+1) + H (gap a (i+1))
        else gap a (i+1) ≤ gap a i + H (gap a i)) →
      (∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, gap a i ≤ K) →
      HasBoundedGaps (D_A (range a)) := by
  constructor
  · rintro ⟨C,hC⟩ a ha hj hr
    refine (gaps_iff a ha ?_).mpr hr
    cases rev
    · left
      exact ⟨C,fun i => Nat.le_trans (hj i) (Nat.add_le_add_left (hC _) _)⟩
    · right
      exact ⟨C,fun i => Nat.le_trans (hj i) (Nat.add_le_add_left (hC _) _)⟩
  · intro h
    by_contra! hbad
    obtain ⟨a,ha,hj,h1,hn⟩ :=
      gaps_sharp H hm hp (fun k => by obtain ⟨t,ht⟩ := hbad k; exact ⟨t,ht.le⟩) rev
    apply hn
    refine h a ha hj ⟨1,fun N => ?_⟩
    obtain ⟨i,hi,hg⟩ := h1 N
    exact ⟨i,hi,hg.le⟩

end Erdos332

/-! ## 11. An explicit example of zero upper Banach density -/

namespace Erdos332
open Set
open scoped Classical

/-- Take successive gaps 1 | 1,2 | 1,2,3,4 | 1,...,8 | ... . -/
def saw (i : ℕ) : ℕ := Sharp.pref (fun n => Sharp.idx false n + 1) i

theorem saw_step (i : ℕ) : saw (i+1) = saw i + (Sharp.idx false i + 1) := rfl

theorem saw_strict : StrictMono saw := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [saw_step]
  omega

theorem saw_incr (i : ℕ) : Sharp.idx false (i+1) = Sharp.idx false i + 1 ∨
    (Sharp.idx false (i+1) = 0 ∧ i ≤ 2 * Sharp.idx false i) := Sharp.next false i

theorem saw_syndetic : HasBoundedGaps (D_A (range saw)) := by
  have he (i : ℕ) : gap saw i = Sharp.idx false i + 1 := by
    rw [gap, saw_step, Nat.add_sub_cancel_left]
  refine (gaps_iff saw saw_strict (.inl ⟨1,fun i => ?_⟩)).mpr ⟨1,fun N => ?_⟩
  · rw [he,he]
    have := saw_incr i
    omega
  · obtain ⟨i,hi,hi'⟩ := Sharp.zeros false N
    exact ⟨i,hi,by rw [he,hi']⟩

private theorem idx_separation (i m : ℕ) (hi : 4*m ≤ i) :
    m ≤ Sharp.idx false i + Sharp.idx false (i+m) := by
  by_cases h : m ≤ Sharp.idx false i
  · omega
  have grow (j : ℕ) (hj : j ≤ m) : Sharp.idx false (i+j) = Sharp.idx false i + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := ih (by omega)
      have h₂ := saw_incr (i+j)
      rw [← Nat.add_assoc]
      omega
  rw [grow m le_rfl]
  omega

theorem saw_distance (i m : ℕ) : saw i + m*m ≤ saw (i+6*m) := by
  let b := i+4*m
  have step (j : ℕ) :
      saw b + saw (b+m) + j*m ≤ saw (b+j) + saw (b+m+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc b j, ← Nat.add_assoc (b+m) j, saw_step (b+j), saw_step (b+m+j),
        Nat.succ_mul]
      have h := idx_separation (b+j) m (by unfold b; omega)
      rw [show b+j+m=b+m+j by omega] at h
      omega
  have h := step m
  have hi := saw_strict.monotone (show i ≤ b by unfold b; omega)
  rw [show i+6*m=b+m+m by unfold b; omega]
  omega

/-- Every interval of length m² contains at most 6m points, uniformly
in the starting position. In particular the upper Banach density is zero. -/
theorem saw_sparse (u m : ℕ) :
    ((Finset.range (m*m)).filter (fun i => ∃ j, saw j = u+i)).card ≤ 6*m := by
  classical
  let S := (Finset.range (m*m)).filter (fun i => ∃ j, saw j = u+i)
  have hx : ∃ j, u ≤ saw j := ⟨u,saw_strict.id_le _⟩
  let t := Nat.find hx
  have ht : u ≤ saw t := Nat.find_spec hx
  have hdist := saw_distance t m
  have sub : S ⊆ (Finset.range (6*m)).image (fun j => saw (t+j) - u) := by
    intro x h
    obtain ⟨hi,j,hj⟩ := Finset.mem_filter.mp h
    have hp := Finset.mem_range.mp hi
    have hlow : t ≤ j := Nat.find_min' hx (by omega)
    have hhigh : j < t+6*m := saw_strict.lt_iff_lt.mp (by omega)
    exact Finset.mem_image.mpr ⟨j-t, Finset.mem_range.mpr (by omega),
      by rw [show t+(j-t) = j by omega, hj, Nat.add_sub_cancel_left]⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans_eq (Finset.card_range _))
end Erdos332

/-! ## 12. Stability and universality under perturbations -/

/-!
# Stability and universality of recurrent differences

If all late displacements belong to one interval of width W, the covering
radius increases by at most W. Conversely, a single increasing sequence can
be perturbed within *any given unbounded allowance* to realize every prescribed
set of positive recurrent differences. The base sequence depends on the
allowance alone, never on the prescribed set.
-/

namespace Erdos332
open Set
open scoped Classical

variable {a b : ℕ → ℕ} {W K R : ℕ}

/-- Each recurrent difference moves by at most the width of the interval
containing all displacements on a tail. -/
theorem recurrent_transfer (ha : StrictMono a)
    (h : ∃ N : ℕ, ∃ c : ℤ, ∀ i ≥ N,
      c ≤ (b i : ℤ) - a i ∧ (b i : ℤ) - a i ≤ c + W)
    {d : ℤ} (hd : d ∈ D_A (range a)) :
    ∃ e ∈ D_A (range b), d - W ≤ e ∧ e ≤ d + W := by
  obtain ⟨N,c,h⟩ := h
  let P (e : ℤ) := {p : ℕ × ℕ |
    p.1 ∈ range b ∧ p.2 ∈ range b ∧ (p.1 : ℤ) - p.2 = e}
  by_contra hn
  have hf (e : ℤ) (he : e ∈ Set.Icc (d-W) (d+W)) : (P e).Finite :=
    Set.not_infinite.mp (fun hi => hn ⟨e, hi, he.1, he.2⟩)
  obtain ⟨M,hM⟩ :=
    (((Set.finite_Icc (d-W) (d+W)).biUnion hf).image Prod.fst).bddAbove
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,hi,he⟩ := recurrent_iff.mp hd
    (a N + M + d.toNat + (-c).toNat + 1)
  have hi' := h i (ha.le_iff_le.mp (by omega))
  have hj' := h j (ha.le_iff_le.mp (by omega))
  have hle : b i ≤ M := by
    apply hM
    refine ⟨(b i,b j), ?_, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨(b i : ℤ) - b j, ⟨by omega, by omega⟩,
      ⟨i,rfl⟩, ⟨j,rfl⟩, rfl⟩
  omega

theorem covers_transfer (ha : StrictMono a)
    (h : ∃ N : ℕ, ∃ c : ℤ, ∀ i ≥ N,
      c ≤ (b i : ℤ) - a i ∧ (b i : ℤ) - a i ≤ c + W)
    (hc : Covers (range a) R) : Covers (range b) (R+W) := by
  intro z
  obtain ⟨d,hd,h₁,h₂⟩ := hc z
  obtain ⟨e,he,h₃,h₄⟩ := recurrent_transfer ha h hd
  exact ⟨e,he,by omega,by omega⟩

/-- A perturbation of size K eventually, in either direction, costs at
most 2K in the covering radius. -/
theorem covers_perturb (ha : StrictMono a)
    (h : ∃ N, ∀ i ≥ N, a i ≤ b i + K ∧ b i ≤ a i + K)
    (hc : Covers (range a) R) : Covers (range b) (R+2*K) := by
  obtain ⟨N,h⟩ := h
  refine covers_transfer ha ⟨N, -(K : ℤ), fun i hi => ?_⟩ hc
  have hx := h i hi
  omega

theorem bounded_perturb_iff (ha : StrictMono a) (hb : StrictMono b)
    (h : ∃ N, ∀ i ≥ N, a i ≤ b i + K ∧ b i ≤ a i + K) :
    HasBoundedGaps (D_A (range a)) ↔ HasBoundedGaps (D_A (range b)) := by
  rw [← covers_iff_bounded, ← covers_iff_bounded]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨_, covers_perturb ha h hr⟩
  · rintro ⟨r,hr⟩
    obtain ⟨N,h⟩ := h
    exact ⟨r + 2*K, covers_perturb hb ⟨N, fun i hi => (h i hi).symm⟩ hr⟩

private theorem recurrent_indices (ha : StrictMono a) (d : ℕ) :
    (d : ℤ) ∈ D_A (range a) ↔
      ∀ N : ℕ, ∃ i j : ℕ, N ≤ i ∧ a j = a i + d := by
  rw [recurrent_iff]
  constructor
  · intro h N
    obtain ⟨_,⟨j,rfl⟩,_,⟨i,rfl⟩,hs,hd⟩ := h (a N + d)
    exact ⟨i,j,ha.le_iff_le.mp (by omega),by omega⟩
  · intro h N
    obtain ⟨i,j,hi,hd⟩ := h N
    have : i ≤ a i := ha.id_le i
    exact ⟨a j,⟨j,rfl⟩,a i,⟨i,rfl⟩,by omega,by omega⟩

private theorem zero_only_of_late_gaps (ha : StrictMono a)
    (h : ∀ d : ℕ, ∃ N, ∀ i ≥ N, a i + d < a (i+1)) :
    D_A (range a) = {0} := by
  have hp (d : ℕ) (hd : (d : ℤ) ∈ D_A (range a)) : d = 0 := by
    obtain ⟨N,hN⟩ := h d
    obtain ⟨i,j,hi,hj⟩ := (recurrent_indices ha d).mp hd N
    have hle := ha.lt_iff_lt.mp (show a j < a (i+1) by rw [hj]; exact hN i hi)
    have := ha.monotone (show j ≤ i by omega)
    omega
  ext z
  rw [mem_singleton_iff]
  constructor
  · intro hz
    by_cases hz' : 0 ≤ z
    · have := hp z.toNat (by rw [Int.toNat_of_nonneg hz']; exact hz)
      omega
    · have := hp (-z).toNat (by rw [Int.toNat_of_nonneg (by omega)]; exact recurrent_neg hz)
      omega
  · rintro rfl
    exact (recurrent_indices ha 0).mpr (fun N => ⟨N,N,le_rfl,by omega⟩)

private theorem select_indices {h : ℕ → ℕ} (hu : ∀ m, ∃ i ≥ m, m ≤ h i) :
    ∃ k : ℕ → ℕ, (∀ n, k n + 1 < k (n+1)) ∧ ∀ n, n ≤ h (k n) := by
  let k : ℕ → ℕ := Nat.rec (Nat.find (hu 0))
    (fun _ i => Nat.find (hu (i+2)))
  have hk (n : ℕ) : k n + 2 ≤ k (n+1) ∧ k n + 2 ≤ h (k (n+1)) :=
    Nat.find_spec (hu (k n+2))
  have hm : StrictMono k := strictMono_nat_of_lt_succ (fun n => by have := hk n; omega)
  refine ⟨k, fun n => (hk n).1, ?_⟩
  rintro (_|n)
  · exact Nat.zero_le _
  · have : n ≤ k n := hm.id_le n
    have := hk n
    omega

/-- The block number at position i is the first n with i ≤ k n. -/
private theorem block_numbers {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ p : ℕ → ℕ, (∀ n, p (k n) = n) ∧ ∀ i, i ≤ k (p i) := by
  have hw (i : ℕ) : ∃ n : ℕ, i ≤ k n := ⟨i, hk.id_le i⟩
  refine ⟨fun i => Nat.find (hw i), fun n => ?_, fun i => Nat.find_spec (hw i)⟩
  exact le_antisymm (Nat.find_min' (hw (k n)) le_rfl)
    (hk.le_iff_le.mp (Nat.find_spec (hw (k n))))

/-- When the proposed distance is a positive member of S, shorten gap n+1
to that distance. Otherwise leave the gap alone. -/
private noncomputable def move (S : Set ℕ) (n : ℕ) : ℕ :=
  let s := (Nat.unpair n).1
  if 0 < s ∧ s ∈ S then n + 1 - s else 0

private theorem move_le (S : Set ℕ) (n : ℕ) : move S n ≤ n := by
  unfold move
  dsimp only
  split <;> omega

private theorem move_mem (S : Set ℕ) (n : ℕ) (h : move S n ≠ 0) :
    n + 1 - move S n ∈ S := by
  have hw := Nat.unpair_left_le n
  unfold move at *
  dsimp only at h ⊢
  split at h
  · rename_i hc
    rw [if_pos hc, Nat.sub_sub_self (by omega)]
    exact hc.2
  · contradiction

private theorem move_pair (S : Set ℕ) {s : ℕ} (hs : 0 < s) (hs' : s ∈ S) (m : ℕ) :
    move S (Nat.pair s m) = Nat.pair s m + 1 - s := by
  simp [move, Nat.unpair_pair, hs, hs']

/-- No condition on how often or how slowly the allowance h becomes
large is needed. Only rightward movements are used. -/
theorem universal_perturbation (h : ℕ → ℕ) (hu : ∀ m, ∃ i ≥ m, m ≤ h i) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ D_A (range a) = {0} ∧
      ∀ S : Set ℕ, ∃ b : ℕ → ℕ, StrictMono b ∧
        (∀ i, a i ≤ b i ∧ b i ≤ a i + h i) ∧
        ∀ d : ℕ, 0 < d → ((d : ℤ) ∈ D_A (range b) ↔ d ∈ S) := by
  obtain ⟨k,hsep,hbudget⟩ := select_indices hu
  have hk : StrictMono k := strictMono_nat_of_lt_succ
    (fun n => by have := hsep n; omega)
  obtain ⟨p,hpk,hkp⟩ := block_numbers hk
  have late (d i : ℕ) (hi : k d ≤ i) : d ≤ p i :=
    hk.le_iff_le.mp (hi.trans (hkp i))
  -- On the nth block every original gap equals n+1.
  let a : ℕ → ℕ := Nat.rec 0 (fun i v => v + p i + 1)
  have step (i : ℕ) : a (i+1) = a i + p i + 1 := rfl
  have ha : StrictMono a :=
    strictMono_nat_of_lt_succ (fun i => by rw [step]; omega)
  have hz : D_A (range a) = {0} := by
    apply zero_only_of_late_gaps ha
    exact fun d => ⟨k d, fun i hi => by rw [step]; have := late d i hi; omega⟩
  refine ⟨a, ha, hz, fun S => ?_⟩
  -- Alter only the sites k n, which are never consecutive.
  let b (i : ℕ) := a i + if i = k (p i) then move S (p i) else 0
  have le (i : ℕ) : a i ≤ b i := Nat.le_add_right _ _
  have lt (i : ℕ) : b i < a (i+1) := by
    have := move_le S (p i)
    rw [step]
    unfold b
    split <;> omega
  have hb : StrictMono b := strictMono_nat_of_lt_succ
    (fun i => (lt i).trans_le (le (i+1)))
  have at_site (n : ℕ) : b (k n) = a (k n) + move S n := by
    simp [b, hpk]
  have next_fixed (n : ℕ) : b (k n + 1) = a (k n + 1) := by
    have ne : k n + 1 ≠ k (p (k n + 1)) := by
      intro he
      have hlt := hk.lt_iff_lt.mp (show k n < k (p (k n + 1)) by omega)
      have := hk.monotone (show n+1 ≤ p (k n + 1) by omega)
      have := hsep n
      omega
    simp [b, ne]
  refine ⟨b,hb,fun i => ⟨le i,?_⟩, fun d hd => ?_⟩
  · by_cases he : i = k (p i)
    · have h₁ := move_le S (p i)
      have h₂ := hbudget (p i)
      rw [← he] at h₂
      simp only [b, if_pos he]
      omega
    · simp [b, he]
  rw [recurrent_indices hb]
  constructor
  · intro hr
    obtain ⟨i,j,hi,he⟩ := hr (k d)
    have hij : i < j := hb.lt_iff_lt.mp (by omega)
    have hle := hb.monotone (show i+1 ≤ j by omega)
    have hd₀ := late d i hi
    have hd₁ := late d (i+1) (by omega)
    -- Every sufficiently late realization of d starts at a moved site.
    have hm : b i ≠ a i := by
      have := le (i+1)
      rw [step] at this
      omega
    have hi' : i = k (p i) := by
      by_contra hn
      exact hm (by simp [b,hn])
    -- It cannot extend beyond the next site.
    have hj : j = i+1 := by
      have hx : b j < b (i+1+1) := by
        have h₁ := lt i
        have h₂ := le (i+1+1)
        rw [step (i+1)] at h₂
        omega
      have : j < i+1+1 := hb.lt_iff_lt.mp hx
      omega
    have hsite := at_site (p i)
    have hnext := next_fixed (p i)
    rw [← hi'] at hsite hnext
    rw [hj,hnext,step] at he
    have hmove : move S (p i) ≠ 0 := by omega
    rw [show d = p i + 1 - move S (p i) by omega]
    exact move_mem S (p i) hmove
  · intro hs N
    let n := Nat.pair d N
    have hN : N ≤ k n := (Nat.right_le_pair d N).trans (hk.id_le n)
    have hdn : d ≤ n := Nat.left_le_pair d N
    have hm : move S n = n + 1 - d := move_pair S hd hs N
    refine ⟨k n,k n + 1,hN,?_⟩
    rw [next_fixed,step,hpk,at_site,hm]
    omega

end Erdos332

/-! ## 13. Optimal radius loss under bounded perturbations -/

/-! # Optimality of the 2K stability bound -/

namespace Erdos332
open Set

/-- The smallest integer radius covering all of ℤ. -/
def ExactRadius (A : Set ℕ) (R : ℕ) : Prop :=
  Covers A R ∧ ∀ r : ℕ, Covers A r → R ≤ r

private theorem cover_distances {a : ℕ → ℕ} {K R : ℕ} (ha : StrictMono a)
    (h : ∀ d : ℕ, 0 < d → d ≤ 2*K+1 ∨ 2*K+1+2*R ≤ d →
      ∀ N, ∃ i ≥ N, a (i+1) = a i + d) :
    Covers (range a) R := by
  have recurs (d : ℕ) (hd : 0 < d) (hw : d ≤ 2*K+1 ∨ 2*K+1+2*R ≤ d) :
      (d : ℤ) ∈ D_A (range a) := by
    rw [recurrent_iff]
    intro N
    obtain ⟨i,hi,he⟩ := h d hd hw N
    have : i ≤ a i := ha.id_le i
    exact ⟨a (i+1),⟨i+1,rfl⟩,a i,⟨i,rfl⟩,by omega,by omega⟩
  have hzero : (0 : ℤ) ∈ D_A (range a) :=
    recurrent_iff.mpr (fun N => ⟨a N, ⟨N,rfl⟩, a N, ⟨N,rfl⟩, ha.id_le N, by omega⟩)
  have pos (z : ℤ) (hz : 0 ≤ z) :
      ∃ d ∈ D_A (range a), z - R ≤ d ∧ d ≤ z + R := by
    by_cases he : z = 0
    · exact ⟨0,hzero,by omega,by omega⟩
    by_cases hsmall : z ≤ 2*K+1
    · exact ⟨_,recurs z.toNat (by omega) (.inl (by omega)),by omega,by omega⟩
    by_cases hmid : z ≤ 2*K+1+R
    · exact ⟨_,recurs (2*K+1) (by omega) (.inl le_rfl),by omega,by omega⟩
    exact ⟨_,recurs (z.toNat+R) (by omega) (.inr (by omega)),by omega,by omega⟩
  intro z
  rcases le_total 0 z with hz | hz
  · exact pos z hz
  obtain ⟨d,hd,h₁,h₂⟩ := pos (-z) (by omega)
  exact ⟨-d,recurrent_neg hd,by omega,by omega⟩

private theorem radius_lower {b : ℕ → ℕ} {T : ℕ} (hb : StrictMono b)
    (h₁ : ∀ i, b (i+1) = b i + 1 ∨ b i + 2*T + 1 ≤ b (i+1))
    (h₂ : ∀ i, i%2 = 1 → b i + 2*T + 1 ≤ b (i+1))
    (r : ℕ) (h : Covers (range b) r) : T ≤ r := by
  obtain ⟨d,hd,hl,hu⟩ := h (T + 1)
  obtain ⟨_,⟨j,rfl⟩,_,⟨i,rfl⟩,_,he⟩ := recurrent_iff.mp hd 0
  by_contra hn
  have hstep := hb.monotone (show i+1 ≤ j from hb.lt_iff_lt.mp (by omega))
  have hsmall : b (i+1) = b i + 1 := (h₁ i).resolve_right (by omega)
  have heven : i%2 ≠ 1 := fun hmod => by have := h₂ i hmod; omega
  have hlarge := h₂ (i+1) (by omega)
  have hj : j < i+1+1 := hb.lt_iff_lt.mp (by omega)
  have hle := hb.monotone (show j ≤ i+1 by omega)
  omega

/-- For all K and R there are two increasing sequences moving by at most K
at every index, with covering radii exactly R and R+2K. -/
theorem perturbation_sharp (K R : ℕ) :
    ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧
      (∀ i, a i ≤ b i + K ∧ b i ≤ a i + K) ∧
      ExactRadius (range a) R ∧ ExactRadius (range b) (R+2*K) := by
  -- Every other gap is a large separator. The intervening distances
  -- repeat the integers 1,…,2K+1 and all integers ≥ 2K+1+2R.
  let s (i : ℕ) := (Nat.unpair (i/2)).1
  let g (i : ℕ) : ℕ :=
    if i%2 = 0 then (if s i ≤ 2*K then s i + 1 else s i + 2*R) else 6*K + 2*R + 1
  let a : ℕ → ℕ := Nat.rec K (fun i x => x + g i)
  have step (i : ℕ) : a (i+1) = a i + g i := rfl
  have ha : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [step]
    unfold g
    split_ifs <;> omega
  have init (i : ℕ) : K ≤ a i := ha.monotone (Nat.zero_le i)
  have hc : Covers (range a) R := by
    apply cover_distances (K := K) ha
    intro d hd hw N
    let t := if d ≤ 2*K+1 then d-1 else d-2*R
    let i := 2 * Nat.pair t N
    have ht : s i = t := by
      unfold s
      rw [show i/2 = Nat.pair t N by unfold i; omega, Nat.unpair_pair]
    have he : i%2 = 0 := by unfold i; omega
    have hN : N ≤ i := by have := Nat.right_le_pair t N; unfold i; omega
    refine ⟨i,hN,?_⟩
    rw [step]
    unfold g
    rw [if_pos he, ht]
    unfold t
    split_ifs <;> omega
  -- Collapse each short pair to neighbors and stretch every long pair by 2K.
  let b (i : ℕ) :=
    if s i ≤ 2*K then (if i%2 = 0 then a i + K else a i + K - s i)
    else if i%2 = 0 then a i - K else a i + K
  have hp (i : ℕ) : a i ≤ b i + K ∧ b i ≤ a i + K := by
    unfold b
    split_ifs <;> omega
  have odd (i : ℕ) (hi : i%2 = 1) : b i + 2*(R+2*K) + 1 ≤ b (i+1) := by
    have h := step i
    unfold g at h
    rw [if_neg (by omega)] at h
    have h₁ := hp i
    have h₂ := hp (i+1)
    omega
  have sizes (i : ℕ) :
      b (i+1) = b i + 1 ∨ b i + 2*(R+2*K) + 1 ≤ b (i+1) := by
    by_cases hi : i%2 = 0
    · have hs : s (i+1) = s i := by unfold s; rw [show (i+1)/2=i/2 by omega]
      have hi' : (i+1)%2 ≠ 0 := by omega
      have h := step i
      unfold g at h
      rw [if_pos hi] at h
      have h₁ := init i
      simp only [b, hs, if_pos hi, if_neg hi']
      by_cases hz : s i ≤ 2*K
      · simp only [if_pos hz] at h ⊢
        omega
      · simp only [if_neg hz] at h ⊢
        omega
    · exact .inr (odd i (by omega))
  have hb : StrictMono b := strictMono_nat_of_lt_succ
    (fun i => by have := sizes i; omega)
  have cost : ∃ N, ∀ i ≥ N, a i ≤ b i + K ∧ b i ≤ a i + K :=
    ⟨0, fun i _ => hp i⟩
  have lower := radius_lower hb sizes odd
  refine ⟨a,b,ha,hb,hp,⟨hc,?_⟩,covers_perturb ha cost hc,lower⟩
  intro r hr
  have := lower _ (covers_perturb ha cost hr)
  omega

end Erdos332

/-! ## 14. Characterization of admissible displacement bounds -/

namespace Erdos332
open Set

/-- Boundedness of the allowance is exactly the condition for bounded gaps
of recurrent differences to be invariant under all admissible perturbations.
Even testing only perturbations to the right suffices. -/
theorem perturbation_threshold (h : ℕ → ℕ) :
    (∃ K, ∀ i, h i ≤ K) ↔
    ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
      (∀ i, a i ≤ b i ∧ b i ≤ a i + h i) →
      (HasBoundedGaps (D_A (range a)) ↔ HasBoundedGaps (D_A (range b))) := by
  constructor
  · rintro ⟨K,hK⟩ a b ha hb hp
    apply bounded_perturb_iff (K := K) ha hb
    refine ⟨0,fun i _ => ?_⟩
    have := hK i
    have := hp i
    omega
  intro stable
  by_contra! hu
  have large (m : ℕ) : ∃ i ≥ m, m ≤ h i := by
    let M := (Finset.range m).sup h
    obtain ⟨i,hi⟩ := hu (M+m)
    have hm : m ≤ i := by
      by_contra! hn
      have : h i ≤ M := Finset.le_sup (Finset.mem_range.mpr hn)
      omega
    exact ⟨i,hm,by omega⟩
  obtain ⟨a,ha,hzero,hA⟩ := universal_perturbation h large
  obtain ⟨b,hb,hp,hB⟩ := hA univ
  have all (d : ℕ) (hd : 0 < d) : (d : ℤ) ∈ D_A (range b) :=
    (hB d hd).mpr (mem_univ _)
  have syndetic : HasBoundedGaps (D_A (range b)) := by
    refine ⟨2,by omega,fun z => ?_⟩
    rcases lt_trichotomy z 0 with hn | he | hp
    · exact ⟨_,recurrent_neg (all (-z).toNat (by omega)),by omega,by omega⟩
    · exact ⟨_,all 1 (by omega),by omega,by omega⟩
    · exact ⟨_,all z.toNat (by omega),by omega,by omega⟩
  obtain ⟨_,_,hs⟩ := (stable a b ha hb hp).mpr syndetic
  obtain ⟨d,hd,h₁,_⟩ := hs 1
  rw [hzero,mem_singleton_iff] at hd
  omega

end Erdos332


/-! ## Public theorem audit -/

#print axioms Erdos332.erdos_332
#print axioms Erdos332.erdos_332_iff
#print axioms Erdos332.exact_radius
#print axioms Erdos332.banach_iff
#print axioms Erdos332.banach_all_iff
#print axioms Erdos332.unrestricted_iff
#print axioms Erdos332.sparse_thick
#print axioms Erdos332.obstruction_iff
#print axioms Erdos332.universal_words
#print axioms Erdos332.countable_tests_fail
#print axioms Erdos332.gaps_iff
#print axioms Erdos332.gaps_sharp
#print axioms Erdos332.covers_perturb
#print axioms Erdos332.bounded_perturb_iff
#print axioms Erdos332.universal_perturbation
#print axioms Erdos332.perturbation_sharp
#print axioms Erdos332.original_target
#print axioms Erdos332.qualitative_iff
#print axioms Erdos332.of_not_null
#print axioms Erdos332.jump_threshold
#print axioms Erdos332.perturbation_threshold
#print axioms Erdos332.saw_syndetic
#print axioms Erdos332.saw_sparse
