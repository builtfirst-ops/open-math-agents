import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H1
-- Credit: @builtfirst-ops

/-!
# Terminal components: repeated primes and S-supported successors

A prime `p` of `n` without a smaller simple odd prime `r ∣ 1 + p^(v_p n)` is
`2`, a repeated odd prime (an element of `S`), or a simple odd prime whose
successor `p + 1` has every odd prime factor in `S` (Mersenne primes included).
Indeed, for a simple odd `p` outside the last class, some odd prime `r ∣ p+1`
lies outside `S`. Then `r ∣ 2n` by the unitary product identity, so `r ∣ n`,
`r` is simple, and `r ≤ (p+1)/2 < p`.

H1 bounds `|S|` and H2 bounds the number of simple odd primes with an
`S`-supported successor, both under the same hypotheses as the step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src fact_pos)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card ≤ A

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (@Finset.filter ℕ (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ∀ r ∈ (p + 1).primeFactors, r = 2 ∨ r ∈ S) (Classical.decPred _) n.primeFactors).card ≤ B

theorem simple_of_not_mem {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h1 := fact_pos hp
  by_contra hne
  apply hpS
  rw [hS]
  exact ⟨hpr, hp2, (hpr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + 1, ?_⟩
  intro n hn S hS hS2 hprod h3 ha hq hz
  have hn0 : n ≠ 0 := hn.2.ne'
  have hcS := hA n hn S hS hS2 hprod h3 ha hq hz
  have hcM := hB n hn S hS hS2 hprod h3 ha hq hz
  set M := @Finset.filter ℕ (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ∀ r ∈ (p + 1).primeFactors, r = 2 ∨ r ∈ S) (Classical.decPred _) n.primeFactors with hM
  refine ⟨insert 2 (S ∪ M), ?_, ?_⟩
  · calc (insert 2 (S ∪ M)).card ≤ (S ∪ M).card + 1 := Finset.card_insert_le _ _
      _ ≤ S.card + M.card + 1 := by
          have := Finset.card_union_le S M
          omega
      _ ≤ A + B + 1 := by omega
  intro p hp hpT
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hpT
  obtain ⟨hp2, hpS, hpM⟩ := hpT
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp1 := simple_of_not_mem hn0 hS hp hp2 hpS
  have hex : ∃ r : ℕ, r.Prime ∧ r ∣ p + 1 ∧ r ≠ 2 ∧ r ∉ S := by
    by_contra hno
    push_neg at hno
    apply hpM
    rw [hM]
    refine (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr ⟨hp, hp2, hp1, fun r hrm => ?_⟩
    have hr := Nat.prime_of_mem_primeFactors hrm
    have hd := Nat.dvd_of_mem_primeFactors hrm
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · exact Or.inr (hno r hr hd hr2)
  obtain ⟨r, hr, hrd, hr2, hrS⟩ := hex
  have hsrc : r ∣ 1 + p ^ n.factorization p := by
    rw [hp1, pow_one, Nat.add_comm]
    exact hrd
  have hr2n := dvd_two_mul_of_src hn hp hsrc
  have hrn : r ∣ n := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hr2n
  have hrP : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  refine ⟨r, hrP, ?_, hr2, simple_of_not_mem hn0 hS hrP hr2 hrS, hsrc⟩
  -- r < p
  have hpodd : p % 2 = 1 := (hpr.eq_two_or_odd).resolve_left hp2
  have hrodd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left hr2
  obtain ⟨k, hk⟩ := hrd
  have hr3 := hr.two_le
  have hp3 := hpr.two_le
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1
