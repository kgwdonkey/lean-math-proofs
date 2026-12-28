import Erdos432Balance

open scoped Pointwise

/-- Check the stated quantitative conclusion directly with no local alias for
the number of distinct sums. -/
example (N j : ℕ) (hj : 1 ≤ j) (h : 2^(4*4^(max 5 j)) ≤ N) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (A+B).Pairwise Nat.Coprime ∧
      (B ∩ Set.Icc 1 N).ncard = j ∧ j ≤ (A ∩ Set.Icc 1 N).ncard ∧
      (∀ s ∈ (A+B) ∩ Set.Icc 1 N, Nat.Prime s) ∧
      (N : ℝ) / (128 * Real.log N) * (Real.log (Real.log N) / (1536 * Real.log N))^(j-1)
        ≤ ((A+B) ∩ Set.Icc 1 N).ncard ∧
      (N : ℝ) / (128 * Real.log N) * (Real.log (Real.log N) / (1536 * Real.log N))^(j-1)
        ≤ (A ∩ Set.Icc 1 N).ncard :=
  Erdos432.Popular.log_lower N j hj h

example (n : ℕ) (hn : 1000000 ≤ n) (A B : Set ℕ) (hc : (A+B).Pairwise Nat.Coprime)
    (m J d l K e : ℤ) (hm : m ≠ 0) (hd : d ≠ 0) (hl : l ≠ 0) (he : e ≠ 0)
    (hb : m.natAbs * d.natAbs * (l.natAbs * e.natAbs) ≤ n) :
    min (Erdos432.Split.hits n A m J d).card (Erdos432.Split.hits n B l K e).card < n^49 :=
  Erdos432.Split.quadratic_bound n hn A B hc m J d l K e hm hd hl he hb

open Filter Asymptotics Erdos432

/-- The power saving depends only on the length and the size of the
opposite set. No assumption about representation multiplicity is used. -/
example : ∀ᶠ X : ℕ in atTop, ∀ A B : Finset ℕ,
    (X:ℝ)^(0.4999999:ℝ) ≤ B.card → (∀ a ∈ A, a ≤ X) → (∀ b ∈ B, b ≤ X) →
    ((A : Set ℕ)+(B : Set ℕ)).Pairwise Nat.Coprime →
    ((∑ t ∈ (A ×ˢ A).image (fun z => z.1 + z.2),
       ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card^2 : ℕ) : ℝ) ≤
       (A.card:ℝ)^2 * (X:ℝ)^(0.4999999:ℝ) :=
  Large.energy_saving

example {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : (A+B).Pairwise Nat.Coprime)
    (δ : ℝ) (hd : 0 < δ)
    (hs : ∀ᶠ X : ℕ in atTop,
      min (Sift.side A X) (Sift.side B X) ≤ (X:ℝ)^(1/2-δ) ∨
      (X:ℝ)^(1/2+δ) ≤ max (Sift.side A X) (Sift.side B X)) (m : ℕ) :
    (fun n : ℕ => (((A+B) ∩ Set.Icc 1 n).ncard:ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ) / Real.log n ^ m) :=
  Large.power_gap ⟨hA,hB,h⟩ δ hd hs m

example {A B : Set ℕ} (v : Valid A B) {m : ℕ}
    (h : ¬ growth A B =o[atTop] gauge m) :
    ∃ S : Set ℕ, (S = A ∨ S = B) ∧ ∃ᶠ X : ℕ in atTop, Large.Escape A B S m X :=
  Large.obstruction v h
