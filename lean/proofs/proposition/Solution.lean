import Target

private def fullPart (r m : ℕ) : ℕ :=
  (m.factorization.support.filter fun p => r ≤ m.factorization p).prod
    fun p => p ^ m.factorization p

private theorem factorPower_pos (m p : ℕ) : 0 < p ^ m.factorization p := by
  by_cases h : p.Prime
  · exact pow_pos h.pos _
  · rw [Nat.factorization_eq_zero_of_not_prime m h, pow_zero]
    decide

private theorem fullPart_pos (r m : ℕ) : 0 < fullPart r m :=
  Finset.prod_pos fun p _ => factorPower_pos m p

private theorem fullPart_perfectPower {r x : ℕ} (hx : x ≠ 0) :
    fullPart r (x ^ r) = x ^ r := by
  unfold fullPart
  have hall : ∀ p ∈ (x ^ r).factorization.support, r ≤ (x ^ r).factorization p := by
    intro p hp
    simp only [Finsupp.mem_support_iff, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul] at hp ⊢
    exact Nat.le_mul_of_pos_right _ (by
      by_contra! h
      exact hp (by simp [Nat.eq_zero_of_le_zero h]))
  rw [Finset.filter_true_of_mem hall]
  exact Nat.prod_factorization_pow_eq_self (pow_ne_zero _ hx)

private theorem fullPart_twoPower_le {r m e : ℕ} (hr : 0 < r)
    (hm : m ≠ 0) (hre : r ≤ e) (hd : 2 ^ e ∣ m) : 2 ^ e ≤ fullPart r m := by
  have hExp := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp hd
  have hMember : 2 ∈ m.factorization.support.filter (fun p => r ≤ m.factorization p) :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), hre.trans hExp⟩
  apply (Nat.pow_le_pow_right (by decide) hExp).trans
  unfold fullPart
  exact Finset.single_le_prod' (f := fun p => p ^ m.factorization p)
    (fun p _ => factorPower_pos m p) hMember

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ r k : ℕ, 3 ≤ r → 2 ≤ k →
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      M * (n : ℝ) ^ (1 + ε) <
        (((Finset.range k).prod (fun i => fullPart r (n + i + 1)) : ℕ) : ℝ)
  intro r k hr hk
  have hrReal : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨1 / (2 * r), by positivity, ?_⟩
  intro M N
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (max ((N : ℝ) + 2) (2 * max M 0))
    (by norm_num : (1 : ℝ) < 2)
  let j := j₀ + r
  let d : ℕ := 2 ^ j
  have hdNat : 0 < d := by dsimp [d]; positivity
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hdNat
  have hLarge : max ((N : ℝ) + 2) (2 * max M 0) < (d : ℝ) := by
    push_cast [d]
    exact hj₀.trans_le (pow_le_pow_right₀ (by norm_num) (by dsimp [j]; omega))
  let x : ℕ := d ^ 2 + 1
  have hx : 2 ≤ x := by
    have h := Nat.one_le_pow 2 d hdNat
    dsimp [x]
    omega
  have hxPow : x ≤ x ^ r := Nat.le_self_pow (by omega) x
  let n := x ^ r - 2
  have hN : N ≤ n := by
    have hReal := (le_max_left ((N : ℝ) + 2) (2 * max M 0)).trans_lt hLarge
    have hnBound : N + 2 ≤ d := by exact_mod_cast hReal.le
    have hdSq : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
    dsimp [n, x] at *
    omega
  have hn : 1 ≤ n := by
    have h : 2 ^ r ≤ x ^ r := Nat.pow_le_pow_left hx r
    have h' : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h'
    dsimp [n]
    omega
  refine ⟨n, hN, hn, ?_⟩
  have hNext : n + 1 = x ^ r - 1 := by dsimp [n]; omega
  have hAfter : n + 1 + 1 = x ^ r := by dsimp [n]; omega
  have hdDvd : 2 ^ (j + j) ∣ n + 1 := by
    rw [hNext, pow_add]
    have h := Nat.sub_one_dvd_pow_sub_one x r
    simpa [x, d, pow_two] using h
  have hFirst : d ^ 2 ≤ fullPart r (n + 1) := by
    have h := fullPart_twoPower_le (by omega : 0 < r) (by omega : n + 1 ≠ 0)
      (by dsimp [j]; omega : r ≤ j + j) hdDvd
    simpa [d, pow_add, pow_two] using h
  have hSecond : fullPart r (n + 1 + 1) = x ^ r := by
    rw [hAfter]
    exact fullPart_perfectPower (by omega)
  have hProd : d ^ 2 * x ^ r ≤ (Finset.range k).prod (fun i => fullPart r (n + i + 1)) := by
    calc
      d ^ 2 * x ^ r ≤ fullPart r (n + 1) * fullPart r (n + 1 + 1) := by
        rw [hSecond]
        exact Nat.mul_le_mul_right _ hFirst
      _ = ({0, 1} : Finset ℕ).prod (fun i => fullPart r (n + i + 1)) := by
        rw [Finset.prod_pair (by decide)]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le'
        (by intro i hi; simp at hi; simp; omega) (fun i _ _ => fullPart_pos r _)
  have hProdReal : (d : ℝ) ^ 2 * (x : ℝ) ^ r ≤
      (((Finset.range k).prod (fun i => fullPart r (n + i + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hProd
  have hxReal : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hRoot : Real.sqrt (x : ℝ) ≤ 2 * (d : ℝ) := by
    have hSquare : (x : ℝ) ≤ (2 * (d : ℝ)) ^ 2 := by
      have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hdNat
      have hxEq : (x : ℝ) = (d : ℝ) ^ 2 + 1 := by simp [x]
      rw [hxEq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hdOne) (show (0 : ℝ) ≤ d + 1 by positivity)]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * (d : ℝ))] using Real.sqrt_le_sqrt hSquare
  have hGrowth : (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤
      (x : ℝ) ^ r * Real.sqrt (x : ℝ) := by
    calc
      (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤
          ((x : ℝ) ^ r) ^ (1 + 1 / (2 * (r : ℝ))) := by
        apply Real.rpow_le_rpow hnReal.le _ (by positivity)
        exact_mod_cast (Nat.sub_le (x ^ r) 2 : n ≤ x ^ r)
      _ = (x : ℝ) ^ r * Real.sqrt (x : ℝ) := by
        rw [Real.rpow_add (pow_pos hxReal _), Real.rpow_one, ← Real.rpow_natCast,
          ← Real.rpow_mul hxReal.le, Real.sqrt_eq_rpow]
        congr 2
        field_simp
  have hCoeff : 2 * max M 0 < (d : ℝ) := (le_max_right _ _).trans_lt hLarge
  calc
    M * (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤
        max M 0 * ((x : ℝ) ^ r * Real.sqrt (x : ℝ)) := by
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hGrowth (le_max_right _ _))
    _ ≤ max M 0 * ((x : ℝ) ^ r * (2 * d)) := by gcongr
    _ = (2 * max M 0) * ((d : ℝ) * (x : ℝ) ^ r) := by ring
    _ < (d : ℝ) * ((d : ℝ) * (x : ℝ) ^ r) := by gcongr
    _ = (d : ℝ) ^ 2 * (x : ℝ) ^ r := by ring
    _ ≤ _ := hProdReal
