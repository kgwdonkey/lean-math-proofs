import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-!
# Prescribing isolated failures of greedy Egyptian underapproximation

A separate strengthening inspired by Erdős problem 206. The original
almost-everywhere question was resolved by V. Kovač. See also Y. Shi's
explicit counterexample, DOI 10.5281/zenodo.23283007.

Main theorem: Egyptian.prescribed_failures. The explicit recursion is
Egyptian.target on a Bool sequence, proved correct in prescribed_pattern.
Numbers assigned to different admissible sequences are distinct.
The indexing starts with the empty approximation at k = 0.
-/

noncomputable section
namespace Egyptian

def val (s : Finset ℕ) : ℝ := ∑ d ∈ s, 1 / (d : ℝ)
def Pos (s : Finset ℕ) : Prop := ∀ d ∈ s, 0 < d
def Best (x : ℝ) (k : ℕ) (y : ℝ) : Prop :=
  (∃ s : Finset ℕ, Pos s ∧ s.card = k ∧ val s = y) ∧ y < x ∧
    ∀ s : Finset ℕ, Pos s → s.card = k → val s < x → val s ≤ y

/-- A pair of unit fractions just above the reciprocal of the central parameter. -/
def D (a : ℕ) : ℝ :=
  1 / ((2 * a - 4 : ℕ) : ℝ) + 1 / ((2 * a + 4 : ℕ) : ℝ)

private lemma D_formula {a : ℕ} (ha : 9 ≤ a) :
    D a = (a : ℝ) / ((a : ℝ)^2 - 4) := by
  have h : (9 : ℝ) ≤ a := by exact_mod_cast ha
  have hl : 0 < 2 * (a : ℝ) - 4 := by linarith
  have hr : 0 < 2 * (a : ℝ) + 4 := by linarith
  have hp : 0 < (a : ℝ)^2 - 4 := by nlinarith
  unfold D
  rw [Nat.cast_sub (by omega : 4 ≤ 2*a)]
  push_cast
  field_simp
  ring

lemma D_lo {a : ℕ} (ha : 9 ≤ a) : 1 / (a : ℝ) < D a := by
  rw [D_formula ha]
  have h : (9 : ℝ) ≤ a := by exact_mod_cast ha
  have ha' : 0 < (a : ℝ) := by linarith
  have hp : 0 < (a : ℝ)^2 - 4 := by nlinarith
  rw [div_lt_div_iff₀ ha' hp]
  nlinarith

lemma D_hi {a : ℕ} (ha : 9 ≤ a) :
    D a + 1 / ((a : ℝ)^2 * 2) < 1 / ((a - 1 : ℕ) : ℝ) := by
  rw [D_formula ha, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
  have h : (9 : ℝ) ≤ a := by exact_mod_cast ha
  have hp : 0 < (a : ℝ)^2 - 4 := by nlinarith
  have hm : 0 < (a : ℝ) - 1 := by linarith
  have hp' : 0 < (a : ℝ)^2 * 2 := by nlinarith
  rw [div_add_div _ _ hp.ne' hp'.ne', div_lt_div_iff₀ (mul_pos hp hp') hm]
  have haux := mul_nonneg (sq_nonneg (a : ℝ)) (show 0 ≤ (a : ℝ) - 7 by linarith)
  linarith

lemma D_ne {a d : ℕ} (ha : 9 ≤ a) (ho : Odd a) (hd : 0 < d) :
    D a ≠ 1 / (a : ℝ) + 1 / (d : ℝ) := by
  rw [D_formula ha]
  have h : (9 : ℝ) ≤ a := by exact_mod_cast ha
  have hp : 0 < (a : ℝ)^2 - 4 := by nlinarith
  have ha' : 0 < (a : ℝ) := by linarith
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  intro he
  rw [div_add_div _ _ ha'.ne' hd'.ne', div_eq_div_iff hp.ne' (mul_pos ha' hd').ne'] at he
  have hx : (a : ℝ)^3 = 4 * (d : ℝ) + 4 * (a : ℝ) := by linarith
  have hx' : a^3 = 4 * d + 4 * a := by exact_mod_cast hx
  obtain ⟨k, hk⟩ := ho.pow (n := 3)
  omega

/-- The denominator budget after removing at most k terms. -/
def B : ℕ → ℕ → ℕ
  | 0, q => q
  | k + 1, q => B k ((k + 1) * q * q)

theorem le_B (k q : ℕ) : q ≤ B k q := by
  induction k generalizing q with
  | zero => exact le_rfl
  | succ k ih =>
    rw [B]
    apply le_trans _ (ih _)
    by_cases hq : q = 0
    · simp [hq]
    · have hp : 0 < (k + 1) * q := Nat.mul_pos (by omega) (by omega)
      exact Nat.le_mul_of_pos_left _ hp

theorem mono_B {k q r : ℕ} (h : q ≤ r) : B k q ≤ B k r := by
  induction k generalizing q r with
  | zero => exact h
  | succ k ih =>
    rw [B, B]
    exact ih (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h)

private theorem val_erase (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) :
    val s = 1 / (a : ℝ) + val (s.erase a) := by
  unfold val
  exact (Finset.add_sum_erase s (fun d : ℕ => 1 / (d : ℝ)) ha).symm

/-- A sum at least p/q has at least one small denominator when p is positive. -/
private theorem small_term {k p q : ℕ} {s : Finset ℕ}
    (hq : 0 < q) (hp : 0 < p) (hc : s.card ≤ k + 1)
    (hl : (p : ℝ) / q ≤ val s) :
    ∃ a ∈ s, a ≤ (k + 1) * q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hk' : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hprod : 0 < (((k + 1) * q : ℕ) : ℝ) := by positivity
  by_contra hn
  have he : s.Nonempty := by
    by_contra hh
    have hz := Finset.not_nonempty_iff_eq_empty.mp hh
    have hpp : 0 < (p : ℝ) / q := by positivity
    rw [hz, val, Finset.sum_empty] at hl
    exact (not_lt_of_ge hl) hpp
  apply (not_lt_of_ge hl)
  calc
    val s < ∑ _a ∈ s, 1 / (((k + 1) * q : ℕ) : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty he
      intro a ha
      have h : (k + 1) * q < a := lt_of_not_ge fun h =>
        hn ⟨a, ha, h⟩
      exact one_div_lt_one_div_of_lt hprod (by exact_mod_cast h)
    _ = (s.card : ℝ) * (1 / (((k + 1) * q : ℕ) : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k + 1 : ℕ) : ℝ) * (1 / (((k + 1) * q : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = 1 / (q : ℝ) := by
      rw [Nat.cast_mul]
      field_simp
    _ ≤ (p : ℝ) / q := div_le_div_of_nonneg_right (by exact_mod_cast hp) hq'.le

/-- If a sum lies just above p/q then a strict sub-sum already equals p/q.
    No hypothesis that p/q is reduced or that the original sum is optimal is needed. -/
theorem gap {k p q : ℕ} {s : Finset ℕ} (hq : 0 < q) (hs : Pos s)
    (hc : s.card ≤ k) (hl : (p : ℝ) / q < val s)
    (hu : val s < (p : ℝ) / q + 1 / (B k q : ℝ)) :
    ∃ u : Finset ℕ, u ⊂ s ∧ val u = (p : ℝ) / q := by
  induction k generalizing p q s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    have : 0 ≤ (p : ℝ) / q := by positivity
    simp [he, val] at hl
    exact False.elim ((not_lt_of_ge this) hl)
  | succ k ih =>
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    by_cases hp : p = 0
    · subst p
      have he : s.Nonempty := by
        by_contra hh
        have h0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
        simp [h0, val] at hl
      exact ⟨∅, Finset.empty_ssubset.mpr he, by simp [val]⟩
    obtain ⟨a, ha, hab⟩ := small_term hq (Nat.pos_of_ne_zero hp) hc hl.le
    have ha0 := hs a ha
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha0
    have hqa : 0 < q * a := Nat.mul_pos hq ha0
    have hqa' : 0 < ((q * a : ℕ) : ℝ) := by exact_mod_cast hqa
    have hb : B k (q * a) ≤ B (k + 1) q := by
      rw [B]
      apply mono_B
      rw [Nat.mul_comm q a]
      exact Nat.mul_le_mul_right _ hab
    have heq := val_erase s a ha
    have hpa : q ≤ p * a := by
      by_contra hn
      have hm : p * a + 1 ≤ q := by omega
      have hstep : (p : ℝ) / q + 1 / ((q * a : ℕ) : ℝ) ≤ 1 / (a : ℝ) := by
        calc
          _ = ((p : ℝ) * a + 1) / ((q : ℝ) * a) := by
            rw [Nat.cast_mul, add_div, mul_div_mul_right _ _ ha'.ne']
          _ ≤ (q : ℝ) / ((q : ℝ) * a) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
          _ = 1 / (a : ℝ) := by
            rw [← mul_div_mul_left (1 : ℝ) (a : ℝ) hq'.ne', mul_one]
      have hrec : 1 / (B (k + 1) q : ℝ) ≤ 1 / ((q * a : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hqa' (by exact_mod_cast (le_B k (q * a)).trans hb)
      have hnn : 0 ≤ val (s.erase a) := by
        exact Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    have hsub : ((p * a - q : ℕ) : ℝ) / ((q * a : ℕ) : ℝ) =
        (p : ℝ) / q - 1 / (a : ℝ) := by
      rw [Nat.cast_sub hpa, Nat.cast_mul, Nat.cast_mul]
      field_simp
    have hrec : 1 / (B (k + 1) q : ℝ) ≤ 1 / (B k (q * a) : ℝ) := by
      have hbpos : 0 < B k (q * a) := hqa.trans_le (le_B _ _)
      exact one_div_le_one_div_of_le (by exact_mod_cast hbpos) (by exact_mod_cast hb)
    have hpos : Pos (s.erase a) := fun d hd => hs d (Finset.mem_erase.mp hd).2
    have hcard : (s.erase a).card ≤ k := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨u, hu', he⟩ := ih (p := p * a - q) hqa hpos hcard
      (by linarith) (by linarith)
    have hau : a ∉ u := fun h => Finset.not_mem_erase _ _ (hu'.1 h)
    have huin : insert a u ⊆ s := by
      exact Finset.insert_subset ha (hu'.1.trans (Finset.erase_subset a s))
    refine ⟨insert a u, ?_, ?_⟩
    · obtain ⟨d, hd, hdu⟩ := (Finset.ssubset_iff_of_subset hu'.1).mp hu'
      exact (Finset.ssubset_iff_of_subset huin).mpr ⟨d, (Finset.mem_erase.mp hd).2,
        fun h => (Finset.mem_insert.mp h).elim (Finset.mem_erase.mp hd).1 hdu⟩
    · have ins : val (insert a u) = 1 / (a : ℝ) + val u := by
        unfold val
        rw [Finset.sum_insert hau]
      linarith

/-- An exact representation has no denominator larger than the budget. -/
theorem bounded_denominators {k p q : ℕ} {s : Finset ℕ} (hq : 0 < q)
    (hs : Pos s) (hc : s.card ≤ k) (he : val s = (p:ℝ) / q) :
    ∀ d ∈ s, d ≤ B k q := by
  induction k generalizing s p q with
  | zero =>
    have hz := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    simp [hz]
  | succ k ih =>
    intro d hd
    have hq' : 0 < (q:ℝ) := by positivity
    have hv : 0 < val s := by
      apply Finset.sum_pos _ ⟨d, hd⟩
      intro i hi
      have := hs i hi
      positivity
    have hp : 0 < p := by
      by_contra! h
      rw [he, Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hv
      exact lt_irrefl _ hv
    obtain ⟨a, ha, hab⟩ := small_term hq hp hc he.ge
    have ha0 := hs a ha
    have ha' : 0 < (a:ℝ) := by positivity
    have hqa : 0 < q * a := Nat.mul_pos hq ha0
    have hb : B k (q * a) ≤ B (k+1) q := by
      rw [B]
      apply mono_B
      rw [Nat.mul_comm q a]
      exact Nat.mul_le_mul_right _ hab
    by_cases hda : d = a
    · subst d
      exact (Nat.le_mul_of_pos_left _ hq).trans ((le_B k (q*a)).trans hb)
    have hr : 0 ≤ val (s.erase a) := Finset.sum_nonneg (fun _ _ => by positivity)
    have heq := val_erase s a ha
    have hle : 1 / (a:ℝ) ≤ (p:ℝ) / q := by linarith
    have hpa : q ≤ p * a := by
      rw [div_le_div_iff₀ ha' hq', one_mul] at hle
      exact_mod_cast hle
    have he' : val (s.erase a) = ((p * a - q : ℕ) : ℝ) / ((q * a : ℕ) : ℝ) := by
      rw [show val (s.erase a) = (p:ℝ) / q - 1 / (a:ℝ) by linarith]
      rw [Nat.cast_sub hpa, Nat.cast_mul, Nat.cast_mul]
      field_simp
    have hc' : (s.erase a).card ≤ k := by rw [Finset.card_erase_of_mem ha]; omega
    have hs' : Pos (s.erase a) := fun i hi => hs i (Finset.mem_erase.mp hi).2
    exact (ih hqa hs' hc' he' d (Finset.mem_erase.mpr ⟨hda, hd⟩)).trans hb

/-! ## Recursive choice of one or two denominators per stage -/

/-- A common denominator; reduction to lowest terms is unnecessary. -/
def den (s : Finset ℕ) : ℕ := ∏ d ∈ s, d

lemma den_pos {s : Finset ℕ} (hs : Pos s) : 0 < den s :=
  Finset.prod_pos hs

lemma mem_le_den {s : Finset ℕ} (hs : Pos s) {d : ℕ} (hd : d ∈ s) :
    d ≤ den s :=
  Nat.le_of_dvd (den_pos hs) (Finset.dvd_prod_of_mem (fun i : ℕ => i) hd)

lemma rational_sum {s : Finset ℕ} (hs : Pos s) :
    ∃ p : ℕ, val s = (p : ℝ) / (den s : ℝ) := by
  refine ⟨∑ d ∈ s, den s / d, ?_⟩
  have hq : 0 < (den s : ℝ) := by exact_mod_cast den_pos hs
  rw [eq_div_iff hq.ne', val, Finset.sum_mul, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hs d hd
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff hd'.ne']
  exact_mod_cast (Nat.div_mul_cancel (show d ∣ den s from
    Finset.dvd_prod_of_mem (fun i : ℕ => i) hd)).symm

/-- The construction uses only natural-number operations at each finite stage. -/
def chooseA (r k q : ℕ) : ℕ := 2 * (4 + B (k+1) q + q^2 + q^r) + 1

variable (σ : ℕ → Bool)

/-- Number of terms used before stage r. A requested failure one step ahead
    uses two terms, otherwise the stage just uses one. -/
def L : ℕ → ℕ
  | 0 => 0
  | r+1 => L r + if σ (L r+1) then 1 else 2

def single (r : ℕ) := σ (L σ r + 1)

lemma L_step (r : ℕ) :
    L σ (r+1) = L σ r + if single σ r then 1 else 2 := rfl

def block (b : Bool) (a : ℕ) (s : Finset ℕ) :=
  if b then insert a s else insert (2*a-4) (insert (2*a+4) s)

def prefixSet : ℕ → Finset ℕ
  | 0 => ∅
  | r+1 => block (single σ r) (chooseA r (L σ r) (den (prefixSet r))) (prefixSet r)

def Q (r : ℕ) := den (prefixSet σ r)
def A (r : ℕ) := chooseA r (L σ r) (Q σ r)
def inc (r : ℕ) := if single σ r then 1 / (A σ r : ℝ) else D (A σ r)
def S (r : ℕ) := val (prefixSet σ r)
def U (r : ℕ) := S σ r + 1 / ((A σ r - 1 : ℕ) : ℝ)
def target : ℝ := sSup (Set.range (S σ))

lemma step_set (r : ℕ) : prefixSet σ (r+1) = block (single σ r) (A σ r) (prefixSet σ r) := rfl
lemma A_ge (r : ℕ) : 9 ≤ A σ r := by unfold A chooseA; omega
lemma A_odd (r : ℕ) : Odd (A σ r) := ⟨_, rfl⟩
lemma Q_lt_A (r : ℕ) : Q σ r < A σ r := by
  have := le_B (L σ r+1) (Q σ r)
  unfold A chooseA
  omega

lemma pos_set (r : ℕ) : Pos (prefixSet σ r) := by
  induction r with
  | zero => simp [Pos, prefixSet]
  | succ r ih =>
    rw [step_set σ, block]
    have := A_ge σ r
    intro i hi
    split at hi
    · rcases Finset.mem_insert.mp hi with h | h
      · omega
      · exact ih i h
    · simp only [Finset.mem_insert] at hi
      rcases hi with h | h | h
      · omega
      · omega
      · exact ih i h

lemma Q_pos (r : ℕ) : 0 < Q σ r := den_pos (pos_set σ r)

lemma fresh (r : ℕ) {d : ℕ} (h : A σ r ≤ d) : d ∉ prefixSet σ r := by
  intro hd
  have : d ≤ Q σ r := mem_le_den (pos_set σ r) hd
  exact (not_le.mpr (Q_lt_A σ r)) (h.trans this)

lemma fresh_left (r : ℕ) : 2*A σ r-4 ∉ insert (2*A σ r+4) (prefixSet σ r) := by
  have := A_ge σ r
  rw [Finset.mem_insert]
  exact not_or.mpr ⟨by omega, fresh σ r (by omega)⟩

lemma card_set (r : ℕ) : (prefixSet σ r).card = L σ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [step_set σ, block, L_step]
    split
    · rw [Finset.card_insert_of_not_mem (fresh σ r le_rfl), ih]
    · rw [Finset.card_insert_of_not_mem (fresh_left σ r),
        Finset.card_insert_of_not_mem (fresh σ r (by omega : A σ r ≤ 2*A σ r+4)), ih]

lemma S_step (r : ℕ) : S σ (r+1) = S σ r + inc σ r := by
  unfold S val inc
  rw [step_set σ, block]
  split
  · rw [Finset.sum_insert (fresh σ r le_rfl), add_comm]
  · rw [Finset.sum_insert (fresh_left σ r),
      Finset.sum_insert (fresh σ r (by omega : A σ r ≤ 2*A σ r+4))]
    unfold D
    ring

lemma next_Q (r : ℕ) : A σ r ≤ Q σ (r+1) := by
  by_cases h : single σ r = true
  · apply mem_le_den (pos_set σ _)
    simp [step_set, block, h]
  · apply le_trans (show A σ r ≤ 2*A σ r+4 by omega)
    apply mem_le_den (pos_set σ _)
    simp [step_set, block, h]

lemma inc_lo (r : ℕ) : 1 / (A σ r : ℝ) ≤ inc σ r := by
  unfold inc
  split
  · exact le_rfl
  · exact (D_lo (A_ge σ r)).le

lemma inc_hi (r : ℕ) : inc σ r ≤ D (A σ r) := by
  unfold inc
  split
  · exact (D_lo (A_ge σ r)).le
  · exact le_rfl

lemma S_mono : StrictMono (S σ) := by
  apply strictMono_nat_of_lt_succ
  intro r
  have h : 0 < A σ r := by have := A_ge σ r; omega
  rw [S_step σ]
  exact lt_add_of_pos_right _ (lt_of_lt_of_le (by positivity) (inc_lo σ r))

lemma U_mono : Antitone (U σ) := by
  apply antitone_nat_of_succ_le
  intro r
  have hr := A_ge σ r
  have hr' : 0 < (A σ r : ℝ) := by exact_mod_cast (show 0 < A σ r by omega)
  have hc : A σ r ^ 2 * 2 ≤ A σ (r+1) - 1 := by
    have hh : A σ r ≤ Q σ (r+1) := by have := next_Q σ r; omega
    have hh' := Nat.pow_le_pow_left hh 2
    unfold A chooseA at *
    omega
  have hc' : (A σ r : ℝ)^2 * 2 ≤ ((A σ (r+1) - 1 : ℕ) : ℝ) := by exact_mod_cast hc
  unfold U
  rw [S_step σ, add_assoc]
  apply add_le_add_left
  exact (add_le_add (inc_hi σ r) (one_div_le_one_div_of_le (by positivity) hc')).trans
    (D_hi hr).le

lemma S_le_U (i j : ℕ) : S σ i ≤ U σ j := by
  have h (l : ℕ) : S σ l ≤ U σ l := le_add_of_nonneg_right (by positivity)
  rcases le_total i j with hl | hl
  · exact ((S_mono σ).monotone hl).trans (h _)
  · exact (h i).trans (U_mono σ hl)

lemma S_lt (r : ℕ) : S σ r < target σ := by
  have hb : BddAbove (Set.range (S σ)) := by
    refine ⟨U σ 0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact S_le_U σ j 0
  exact (S_mono σ (Nat.lt_succ_self r)).trans_le (le_csSup hb ⟨r+1, rfl⟩)

lemma upper (r : ℕ) : target σ ≤ U σ r := by
  apply csSup_le (Set.range_nonempty (S σ))
  rintro _ ⟨i, rfl⟩
  exact S_le_U σ i r

lemma target_pos : 0 < target σ := by simpa [S, val, prefixSet] using S_lt σ 0

/-! ## Exact optimality, including ties -/

/-- A sum just above Sᵣ, with at most L(r)+1 terms, contains an exact copy of Sᵣ. -/
lemma lock {r : ℕ} {s : Finset ℕ} (hs : Pos s) (hc : s.card ≤ L σ r+1)
    (hl : S σ r < val s) (hu : val s < target σ) :
    ∃ u : Finset ℕ, u ⊂ s ∧ val u = S σ r := by
  obtain ⟨p, hp⟩ := rational_sum (pos_set σ r)
  change S σ r = (p:ℝ) / (Q σ r : ℝ) at hp
  have hb : 0 < B (L σ r+1) (Q σ r) := (Q_pos σ r).trans_le (le_B _ _)
  have hb' : B (L σ r+1) (Q σ r) ≤ A σ r - 1 := by unfold A chooseA; omega
  have h : val s < S σ r + 1 / (B (L σ r+1) (Q σ r) : ℝ) :=
    (hu.trans_le (upper σ r)).trans_le
      (add_le_add_left (one_div_le_one_div_of_le (by exact_mod_cast hb)
        (by exact_mod_cast hb')) _)
  rw [hp] at hl h ⊢
  exact gap (Q_pos σ r) hs hc hl h

def T (r : ℕ) := S σ r + 1 / (A σ r : ℝ)
def Minimal (r : ℕ) : Prop :=
  ∀ s : Finset ℕ, Pos s → val s = S σ r → L σ r ≤ s.card

lemma T_le_next (r : ℕ) : T σ r ≤ S σ (r+1) := by
  rw [S_step]
  exact add_le_add_left (inc_lo σ r) _

lemma T_lt_next {r : ℕ} (h : single σ r = false) : T σ r < S σ (r+1) := by
  rw [S_step, inc, h, if_neg (by decide : ¬ false = true)]
  exact add_lt_add_left (D_lo (A_ge σ r)) _

/-- At most one free term is left after the exact subrepresentation.
    This uses no uniqueness assumption for Egyptian fractions. -/
lemma one_left {r : ℕ} (hm : Minimal σ r) {s : Finset ℕ} (hs : Pos s)
    (hc : s.card ≤ L σ r+1) (hl : S σ r < val s) (hu : val s < target σ) :
    s.card = L σ r+1 ∧ val s ≤ T σ r := by
  obtain ⟨u, hus, hv⟩ := lock σ hs hc hl hu
  have hu' : Pos u := fun i hi => hs i (hus.1 hi)
  have hmin := hm u hu' hv
  have hlt := Finset.card_lt_card hus
  have hsmall : (s \ u).card = 1 := by rw [Finset.card_sdiff hus.1]; omega
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hsmall
  have hd0 : 0 < d := hs d (Finset.sdiff_subset (hd.symm ▸ (Finset.mem_singleton_self d) :
    d ∈ s \ u))
  have hdv : val (s \ u) + val u = val s := Finset.sum_sdiff hus.1
  rw [hd, hv, add_comm] at hdv
  have eq : S σ r + 1 / (d : ℝ) = val s := by simpa [val] using hdv
  have hbound := hu.trans_le (upper σ r)
  unfold U at hbound
  rw [← eq] at hbound
  have hdge : A σ r ≤ d := by
    by_contra hh
    have hle : d ≤ A σ r-1 := by omega
    have hratio : 1 / ((A σ r - 1 : ℕ) : ℝ) ≤ 1 / (d:ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
    exact (not_lt.mpr (add_le_add_left hratio _)) hbound
  refine ⟨by omega, ?_⟩
  rw [← eq, T]
  have ha : 0 < A σ r := by have := A_ge σ r; omega
  exact add_le_add_left (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast hdge)) _

lemma minimal (r : ℕ) : Minimal σ r := by
  induction r with
  | zero => intro s _ _; exact Nat.zero_le _
  | succ r ih =>
    intro s hs heq
    by_contra hh
    rw [L_step] at hh
    have hc : s.card ≤ L σ r+1 := by split at hh <;> omega
    have hl : S σ r < val s := heq.symm ▸ S_mono σ (Nat.lt_succ_self r)
    have hu : val s < target σ := heq.symm ▸ S_lt σ (r+1)
    obtain ⟨hc', hb⟩ := one_left σ ih hs hc hl hu
    have h : single σ r = false := by
      cases he : single σ r
      · rfl
      · rw [he, if_pos rfl] at hh
        omega
    exact (not_lt.mpr hb) (heq.symm ▸ T_lt_next σ h)

lemma best_start (r : ℕ) : Best (target σ) (L σ r) (S σ r) := by
  refine ⟨⟨prefixSet σ r, pos_set σ r, card_set σ r, rfl⟩, S_lt σ r, ?_⟩
  intro s hs hc hu
  by_contra! hl
  have := (one_left σ (minimal σ r) hs (by omega) hl hu).1
  omega

def midSet (r : ℕ) := insert (A σ r) (prefixSet σ r)
lemma mid_spec (r : ℕ) :
    Pos (midSet σ r) ∧ (midSet σ r).card = L σ r+1 ∧ val (midSet σ r) = T σ r := by
  unfold midSet
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with h | h
    · have := A_ge σ r; omega
    · exact pos_set σ r d h
  · rw [Finset.card_insert_of_not_mem (fresh σ r le_rfl), card_set]
  · unfold T S val
    rw [Finset.sum_insert (fresh σ r le_rfl), add_comm]

lemma best_mid (r : ℕ) : Best (target σ) (L σ r+1) (T σ r) := by
  refine ⟨⟨midSet σ r, mid_spec σ r⟩, (T_le_next σ r).trans_lt (S_lt σ _), ?_⟩
  intro s hs hc hu
  by_cases hl : S σ r < val s
  · exact (one_left σ (minimal σ r) hs hc.le hl hu).2
  · exact (le_of_not_gt hl).trans (le_add_of_nonneg_right (by positivity))

/-! ## Success and failure of individual greedy steps -/

/-- The preceding maximum admits an optimal greedy one-term extension.
The minimum compares against all unused positive denominators, and the
set witnessing the preceding maximum may be chosen freely in case of ties. -/
def GreedyStep (x : ℝ) (k : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (d : ℕ), Pos s ∧ s.card = k ∧ Best x k (val s) ∧
    0 < d ∧ d ∉ s ∧ Best x (k+1) (val s + 1 / (d : ℝ)) ∧
    ∀ m : ℕ, 0 < m → m ∉ s → val s + 1 / (m : ℝ) < x → d ≤ m

lemma unique_best {x y z : ℝ} {k : ℕ} (hy : Best x k y) (hz : Best x k z) :
    y = z := by
  obtain ⟨s, hs, hc, h⟩ := hy.1
  obtain ⟨t, ht, htc, h'⟩ := hz.1
  subst y z
  exact le_antisymm (hz.2.2 s hs hc hy.2.1) (hy.2.2 t ht htc hz.2.1)

lemma greedy_of_pair {x : ℝ} {k d : ℕ} {s : Finset ℕ}
    (hs : Pos s) (hc : s.card = k) (hy : Best x k (val s))
    (hd : 0 < d) (hn : d ∉ s) (hz : Best x (k+1) (val s + 1 / (d : ℝ))) :
    GreedyStep x k := by
  refine ⟨s, d, hs, hc, hy, hd, hn, hz, ?_⟩
  intro m hm hms hlt
  have hp : Pos (insert m s) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hm
    · exact hs i hi
  have hcard : (insert m s).card = k+1 := by
    rw [Finset.card_insert_of_not_mem hms, hc]
  have hval : val (insert m s) = val s + 1 / (m : ℝ) := by
    unfold val
    rw [Finset.sum_insert hms, add_comm]
  have hmax := hz.2.2 _ hp hcard (hval.trans_lt hlt)
  rw [hval] at hmax
  by_contra! h
  have : 1 / (d : ℝ) < 1 / (m : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast h)
  exact (not_lt.mpr hmax) (add_lt_add_left this _)

lemma greedy_start (r : ℕ) : GreedyStep (target σ) (L σ r) := by
  have ha := A_ge σ r
  exact greedy_of_pair (pos_set σ r) (card_set σ r) (best_start σ r)
    (show 0 < A σ r by omega) (fresh σ r le_rfl) (best_mid σ r)

/-- At a failure even the difference of the two optimal values is not a unit
    fraction, regardless of which representations attain the maxima. -/
def UnitJump (x : ℝ) (k : ℕ) : Prop :=
  ∃ (y : ℝ) (d : ℕ), 0 < d ∧ Best x k y ∧ Best x (k+1) (y + 1 / (d : ℝ))

lemma step_jump {x : ℝ} {k : ℕ} (h : GreedyStep x k) : UnitJump x k := by
  obtain ⟨s,d,_,_,hy,hd,_,hz,_⟩ := h
  exact ⟨val s,d,hd,hy,hz⟩

lemma double_failure {r : ℕ} (h : single σ r = false) :
    ¬ UnitJump (target σ) (L σ r + 1) := by
  rintro ⟨y,d,hd,hy,hz⟩
  have hn := best_start σ (r+1)
  rw [L_step, h, if_neg (by decide : ¬ false = true)] at hn
  have he := unique_best hn hz
  rw [unique_best hy (best_mid σ r), S_step, inc, h,
    if_neg (by decide : ¬ false = true), T, add_assoc] at he
  exact D_ne (A_ge σ r) (A_odd σ r) hd (add_left_cancel he)

/-- The input flag at 0 is true; there are no two consecutive false flags. -/
def Spaced : Prop :=
  σ 0 = true ∧ ∀ k, σ k = false → σ (k+1) = true

lemma start_flag (hs : Spaced σ) (r : ℕ) : σ (L σ r) = true := by
  cases r with
  | zero => exact hs.1
  | succ r =>
    rw [L_step]
    split
    · assumption
    · apply hs.2 (L σ r+1)
      simpa [single] using (show single σ r ≠ true by assumption)

lemma covers (k : ℕ) :
    ∃ r, k = L σ r ∨ (k = L σ r + 1 ∧ single σ r = false) := by
  induction k with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨r, h | ⟨h,h'⟩⟩ := ih
    · cases he : single σ r with
      | true =>
        refine ⟨r+1, Or.inl ?_⟩
        rw [L_step, he, if_pos rfl, h]
      | false => exact ⟨r, Or.inr ⟨by omega, he⟩⟩
    · refine ⟨r+1, Or.inl ?_⟩
      rw [L_step, h', if_neg (by decide : ¬ false = true), h]

lemma realize (hs : Spaced σ) (k : ℕ) :
    (∃ y, Best (target σ) k y) ∧
    (GreedyStep (target σ) k ↔ σ k = true) ∧
    (UnitJump (target σ) k ↔ σ k = true) := by
  obtain ⟨r, h | ⟨h,h'⟩⟩ := covers σ k
  · subst k
    have hy := greedy_start σ r
    have he := start_flag σ hs r
    exact ⟨⟨_, best_start σ r⟩, ⟨fun _ => he, fun _ => hy⟩,
      ⟨fun _ => he, fun _ => step_jump hy⟩⟩
  · subst k
    have hf := double_failure σ h'
    change σ (L σ r + 1) = false at h'
    exact ⟨⟨_, best_mid σ r⟩, by simp [h', show ¬ GreedyStep _ _ from fun g => hf (step_jump g)],
      by simp [h', hf]⟩

/-! ## Diophantine approximation and the pattern theorem -/

lemma liouville_target : Liouville (target σ) := by
  intro n
  let r := n+1
  obtain ⟨p, hp⟩ := rational_sum (pos_set σ r)
  change S σ r = (p : ℝ) / (Q σ r : ℝ) at hp
  have hq : 1 < Q σ r := by
    have := next_Q σ n
    have := A_ge σ n
    unfold r
    omega
  have hpow : Q σ r ^ n < A σ r - 1 := by
    have he : Q σ r ^ n ≤ Q σ r ^ r :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    unfold A chooseA
    omega
  refine ⟨p, Q σ r, by exact_mod_cast hq, ?_, ?_⟩
  · push_cast
    rw [← hp]
    exact (S_lt σ r).ne'
  · push_cast
    rw [← hp, abs_of_pos (sub_pos.mpr (S_lt σ r))]
    have hh := upper σ r
    unfold U at hh
    have hqq : 0 < (Q σ r : ℝ) := by positivity
    apply lt_of_le_of_lt (show target σ - S σ r ≤ 1 / ((A σ r-1 : ℕ) : ℝ) by linarith)
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hpow)

lemma target_lt_one : target σ < 1 := by
  have ha := A_ge σ 0
  apply lt_of_le_of_lt (upper σ 0)
  have hz : S σ 0 = 0 := by simp [S, val, prefixSet]
  rw [U, hz, zero_add]
  have h : (1:ℝ) < ((A σ 0-1 : ℕ):ℝ) := by exact_mod_cast (show 1 < A σ 0-1 by omega)
  simpa using (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) h)

/-- Prescribe all the isolated failures, for the best strict underapproximations
    with distinct positive denominators. The same x works at every order. -/
theorem prescribed_pattern (hs : Spaced σ) :
    0 < target σ ∧ target σ < 1 ∧ Liouville (target σ) ∧
    Transcendental ℤ (target σ) ∧
    ∀ k : ℕ, (∃ y, Best (target σ) k y) ∧
      (GreedyStep (target σ) k ↔ σ k = true) ∧
      (UnitJump (target σ) k ↔ σ k = true) :=
  ⟨target_pos σ, target_lt_one σ, liouville_target σ,
    (liouville_target σ).transcendental, realize σ hs⟩

theorem injective_target {σ τ : ℕ → Bool} (hs : Spaced σ) (ht : Spaced τ)
    (he : target σ = target τ) : σ = τ := by
  funext k
  have h := (realize σ hs k).2.1
  rw [he, (realize τ ht k).2.1] at h
  cases h₁ : σ k <;> cases h₂ : τ k <;> simp_all

def alternating (k : ℕ) : Bool := decide (k % 2 = 0)
lemma alternating_spaced : Spaced alternating := by
  refine ⟨rfl, ?_⟩
  intro k
  simp [alternating]
  omega

theorem all_odd_fail (r : ℕ) : ¬ UnitJump (target alternating) (2*r+1) := by
  rw [(realize alternating alternating_spaced _).2.2]
  simp [alternating]

theorem not_eventually_greedy :
    ¬ ∃ N : ℕ, ∀ k ≥ N, GreedyStep (target alternating) k := by
  rintro ⟨N,h⟩
  exact all_odd_fail N (step_jump (h (2*N+1) (by omega)))

/-- A uniform extension, even if there are multiple optimizing sets.
    At a successful index one and the same least denominator works for all of them. -/
def UniformStep (x : ℝ) (k : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ s : Finset ℕ, Pos s → s.card = k → Best x k (val s) →
    d ∉ s ∧ Best x (k+1) (val s + 1 / (d : ℝ)) ∧
    ∀ m : ℕ, 0 < m → m ∉ s → val s + 1 / (m : ℝ) < x → d ≤ m

lemma uniform_start (r : ℕ) : UniformStep (target σ) (L σ r) := by
  have hda : 0 < A σ r := by have := A_ge σ r; omega
  refine ⟨A σ r, hda, ?_⟩
  intro s hs hc hopt
  have heq := unique_best hopt (best_start σ r)
  have hn : A σ r ∉ s := by
    intro hmem
    obtain ⟨p, hp⟩ := rational_sum (pos_set σ r)
    change S σ r = (p:ℝ) / (Q σ r : ℝ) at hp
    have hm := bounded_denominators (k := L σ r + 1) (Q_pos σ r) hs (by omega)
      (heq.trans hp) _ hmem
    unfold A chooseA at hm
    omega
  refine ⟨hn, ?_, ?_⟩
  · rw [heq]
    exact best_mid σ r
  · intro m hm _ hx
    have hu := hx.trans_le (upper σ r)
    rw [heq, U] at hu
    by_contra! hh
    have hm' : m ≤ A σ r-1 := by omega
    have hdiv : 1 / ((A σ r-1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm')
    exact (not_lt_of_ge (add_le_add_left hdiv _)) hu

lemma uniform_pattern (hs : Spaced σ) (k : ℕ) :
    UniformStep (target σ) k ↔ σ k = true := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (realize σ hs k).1
    obtain ⟨s, hp, hc, he⟩ := hy.1
    subst y
    obtain ⟨d,hd,hext⟩ := h
    exact (realize σ hs k).2.1.mp ⟨s,d,hp,hc,hy,hd,hext s hp hc hy⟩
  · intro hk
    obtain ⟨r,h | ⟨h,h'⟩⟩ := covers σ k
    · subst k; exact uniform_start σ r
    · subst k
      change σ (L σ r+1) = false at h'
      simp [hk] at h'

/-- Final set-theoretic formulation. F is the set of failed k → k+1 transitions. -/
theorem prescribed_failures (F : Set ℕ) (h0 : 0 ∉ F)
    (hF : ∀ k ∈ F, k+1 ∉ F) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Liouville x ∧ Transcendental ℤ x ∧
      ∀ k : ℕ, (∃ y, Best x k y) ∧
        (GreedyStep x k ↔ k ∉ F) ∧ (UnitJump x k ↔ k ∉ F) ∧
        (UniformStep x k ↔ k ∉ F) := by
  classical
  let bits : ℕ → Bool := fun k => decide (k ∉ F)
  have hb : Spaced bits := by
    refine ⟨by simp [bits, h0], ?_⟩
    intro i hi
    simp [bits] at hi ⊢
    exact hF i hi
  obtain ⟨hp,hu,hl,ht,hr⟩ := prescribed_pattern bits hb
  refine ⟨target bits,hp,hu,hl,ht,fun k => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hr k
  have h₄ := uniform_pattern bits hb k
  have hm : bits k = true ↔ k ∉ F := by simp [bits]
  exact ⟨h₁,h₂.trans hm,h₃.trans hm,h₄.trans hm⟩

/-- Numerical check of the first failure in the alternating example. -/
theorem first_failure :
    Best (target alternating) 1 (1/15) ∧
    Best (target alternating) 2 (15/221) ∧
    (1:ℝ)/15 + 1/829 < 15/221 ∧
    target alternating < 1/15 + 1/828 := by
  have hz : S alternating 0 = 0 := by simp [S, val, prefixSet]
  have ha : A alternating 0 = 15 := by
    norm_num [A, chooseA, Q, den, prefixSet, L, B]
  have hd : S alternating 1 = 15/221 := by
    rw [S_step alternating 0, hz, inc, ha]
    norm_num [single, L, alternating, D]
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · have h := best_mid alternating 0
    rw [T, ha, hz, show L alternating 0 = 0 by rfl] at h
    simpa using h
  · have h := best_start alternating 1
    rw [hd, show L alternating 1 = 2 by rfl] at h
    exact h
  · have hq : Q alternating 1 = 884 := by
      unfold Q
      rw [step_set alternating 0, ha]
      norm_num [block, single, L, alternating, den, show prefixSet alternating 0 = ∅ by rfl]
    have ha1 : A alternating 1 = 241653520214949438079098897 := by
      rw [A, hq, show L alternating 1 = 2 by rfl]
      norm_num [chooseA, B]
    apply lt_of_le_of_lt (upper alternating 1)
    rw [U, hd, ha1]
    norm_num

end Egyptian

#print axioms Egyptian.prescribed_failures
#print axioms Egyptian.prescribed_pattern
#print axioms Egyptian.injective_target
#print axioms Egyptian.not_eventually_greedy
#print axioms Egyptian.first_failure
