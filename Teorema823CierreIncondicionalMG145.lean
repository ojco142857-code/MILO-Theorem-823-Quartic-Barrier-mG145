import Mathlib.Tactic

namespace CuadradosMagicos3x3.Nivel3.Seccion8_47.PellM145

theorem identidades_pell_rama_unica_mG145 (A B F : ℤ)
    (h1 : A^2 - 32 * A * B - 34 * B^2 = 1)
    (h2 : A^2 + 32 * A * B - 34 * B^2 = F^2) :
    64 * A * B = F^2 - 1 ∧ 2 * (A^2 - 34 * B^2) = F^2 + 1 := by
  refine ⟨by linarith, by linarith⟩

theorem coprime_mul_eq_prime_pow_of_lt (w1 w2 p e : ℕ)
    (hp : Nat.Prime p)
    (hcop : Nat.Coprime w1 w2)
    (hmul : w1 * w2 = p ^ e)
    (hlt : w1 < w2) :
    w1 = 1 ∧ w2 = p ^ e := by
  have hw1_pos : 0 < w1 := by
    by_contra h0
    have hw0 : w1 = 0 := by omega
    rw [hw0, zero_mul] at hmul
    exact (pow_ne_zero e hp.ne_zero) hmul.symm
  have hw1_eq1 : w1 = 1 := by
    by_contra hne1
    obtain ⟨q1, hq1_prime, hq1_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hq1_pe : q1 ∣ p ^ e := dvd_trans hq1_dvd ⟨w2, hmul.symm⟩
    have hq1_p : q1 = p := (Nat.prime_dvd_prime_iff_eq hq1_prime hp).mp (hq1_prime.dvd_of_dvd_pow hq1_pe)
    rw [hq1_p] at hq1_dvd
    have hw2_ne1 : w2 ≠ 1 := by omega
    obtain ⟨q2, hq2_prime, hq2_dvd⟩ := Nat.exists_prime_and_dvd hw2_ne1
    have hq2_pe : q2 ∣ p ^ e := dvd_trans hq2_dvd ⟨w1, by rw [mul_comm]; exact hmul.symm⟩
    have hq2_p : q2 = p := (Nat.prime_dvd_prime_iff_eq hq2_prime hp).mp (hq2_prime.dvd_of_dvd_pow hq2_pe)
    rw [hq2_p] at hq2_dvd
    have hpg : p ∣ Nat.gcd w1 w2 := Nat.dvd_gcd hq1_dvd hq2_dvd
    rw [hcop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  refine ⟨hw1_eq1, ?_⟩
  rw [hw1_eq1, one_mul] at hmul
  exact hmul

private lemma identidad_32_LA_sq_neg (L_A g_abs F AB : ℤ)
    (hAB_eq : 64 * AB = F ^ 2 - 1)
    (hg_eq : 2 * g_abs = F ^ 2 + 1)
    (hL : L_A ^ 2 = g_abs ^ 2 - 19584 * AB ^ 2) :
    32 * L_A ^ 2 = 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 := by
  have h128 : (128 : ℤ) * (32 * L_A ^ 2) = 128 * (32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2) := by
    have h4096_L : 4096 * L_A ^ 2 = 1024 * (2 * g_abs) ^ 2 - 19584 * (64 * AB) ^ 2 := by
      have h1 : (4096 : ℤ) = 1024 * 4 := by norm_num
      have h2 : (4096 : ℤ) * 19584 = 19584 * 64 ^ 2 := by norm_num
      calc 4096 * L_A ^ 2 = 4096 * (g_abs ^ 2 - 19584 * AB ^ 2) := by rw [hL]
      _ = (1024 * 4) * g_abs ^ 2 - (4096 * 19584) * AB ^ 2 := by rw [← h1]; ring
      _ = 1024 * (2 * g_abs) ^ 2 - 19584 * (64 * AB) ^ 2 := by rw [h2]; ring
    rw [hg_eq, hAB_eq] at h4096_L
    have h4096_eq : (128 : ℤ) * 32 = 4096 := by norm_num
    have h128_145 : (128 : ℤ) * 145 = 18560 := by norm_num
    have h19584_sub : (19584 : ℤ) - 1024 = 18560 := by norm_num
    calc (128 : ℤ) * (32 * L_A ^ 2) = 4096 * L_A ^ 2 := by rw [← mul_assoc, h4096_eq]
    _ = 1024 * (F ^ 2 + 1) ^ 2 - 19584 * (F ^ 2 - 1) ^ 2 := h4096_L
    _ = 1024 * ((F ^ 2 + 1) ^ 2 - (F ^ 2 - 1) ^ 2) - (19584 - 1024) * (F ^ 2 - 1) ^ 2 := by ring
    _ = 4096 * F ^ 2 - 18560 * (F ^ 2 - 1) ^ 2 := by rw [h19584_sub]; ring
    _ = 128 * (32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2) := by
      rw [← h4096_eq, ← h128_145]; ring
  exact mul_left_cancel₀ (by norm_num) h128

private lemma contradiccion_32_LA_sq (L_A F : ℤ)
    (hF2_ge2 : 2 ≤ F ^ 2)
    (h32 : 32 * L_A ^ 2 = 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2) :
    False := by
  have hL0 : 0 ≤ 32 * L_A ^ 2 := by nlinarith [sq_nonneg L_A]
  have hdecomp : 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 =
      -145 * (F ^ 2 - 2) ^ 2 - 258 * (F ^ 2 - 2) - 81 := by ring
  have hsq0 : 0 ≤ (F ^ 2 - 2) ^ 2 := sq_nonneg (F ^ 2 - 2)
  linarith

theorem cierre_rama_unica_mG145_potencia_prima
    (g F L_A : ℤ) (A B w1 w2 p e : ℕ)
    (hp : Nat.Prime p)
    (hF_odd : F % 2 = 1)
    (hcop_gF : Nat.Coprime g.natAbs F.natAbs)
    (hF_pow : F.natAbs = p ^ e)
    (hA_pos : 0 < A) (hB_pos : 0 < B)
    (hg_eq : (g.natAbs : ℤ) = (A : ℤ) ^ 2 - 34 * (B : ℤ) ^ 2)
    (hw1 : (w1 : ℤ) ^ 2 = (A : ℤ) ^ 2 - 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2)
    (hw2 : (w2 : ℤ) ^ 2 = (A : ℤ) ^ 2 + 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2)
    (hw1w2 : w1 * w2 = F.natAbs)
    (hL : L_A ^ 2 = (g.natAbs : ℤ) ^ 2 - 19584 * ((A : ℤ) * (B : ℤ)) ^ 2) :
    False := by
  have hsum_w : w1 ^ 2 + w2 ^ 2 = 2 * g.natAbs := by
    have hz : ((w1 ^ 2 + w2 ^ 2 : ℕ) : ℤ) = ((2 * g.natAbs : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact Int.ofNat.inj hz
  have hFN_odd : F.natAbs % 2 = 1 := by
    have : (F.natAbs : ℤ) % 2 = 1 := by rcases Int.natAbs_eq F with h | h <;> omega
    exact_mod_cast this
  have hcop_w1w2 : Nat.Coprime w1 w2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqw1 : q ∣ w1 := dvd_trans hqd (Nat.gcd_dvd_left w1 w2)
    have hqw2 : q ∣ w2 := dvd_trans hqd (Nat.gcd_dvd_right w1 w2)
    have hqF : q ∣ F.natAbs := dvd_trans hqw1 ⟨w2, hw1w2.symm⟩
    have hq_ne2 : q ≠ 2 := by intro h2; subst h2; obtain ⟨m, hm⟩ := hqF; omega
    have hq_2g : q ∣ 2 * g.natAbs := by
      rw [← hsum_w]
      exact dvd_add (dvd_pow hqw1 (by norm_num)) (dvd_pow hqw2 (by norm_num))
    have hq_not2 : ¬ (q ∣ 2) := by
      intro h2
      exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2)
    have hqg : q ∣ g.natAbs := (hq.dvd_mul.mp hq_2g).resolve_left hq_not2
    have hqgF : q ∣ Nat.gcd g.natAbs F.natAbs := Nat.dvd_gcd hqg hqF
    rw [hcop_gF.gcd_eq_one] at hqgF
    exact hq.not_dvd_one hqgF
  have hw1_lt_w2 : w1 < w2 := by
    have hAB_pos : 0 < (A : ℤ) * (B : ℤ) := by positivity
    have hsq_lt : (w1 : ℤ) ^ 2 < (w2 : ℤ) ^ 2 := by linarith
    have hnat_lt : w1 ^ 2 < w2 ^ 2 := by exact_mod_cast hsq_lt
    nlinarith
  have hmul_pe : w1 * w2 = p ^ e := by rw [hw1w2, hF_pow]
  obtain ⟨hw1_eq1, hw2_eq_pe⟩ := coprime_mul_eq_prime_pow_of_lt w1 w2 p e hp hcop_w1w2 hmul_pe hw1_lt_w2
  have h1_pell : (A : ℤ) ^ 2 - 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2 = 1 := by
    rw [← hw1, hw1_eq1]; norm_num
  have h2_pell : (A : ℤ) ^ 2 + 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2 = F ^ 2 := by
    have hF_sq : (F.natAbs : ℤ) ^ 2 = F ^ 2 := by simp
    rw [← hw2, hw2_eq_pe, ← hF_pow, hF_sq]
  obtain ⟨h64AB, h2g⟩ := identidades_pell_rama_unica_mG145 A B F h1_pell h2_pell
  have hAB_eq : 64 * ((A : ℤ) * (B : ℤ)) = F ^ 2 - 1 := by linarith
  have hg2_eq : 2 * (g.natAbs : ℤ) = F ^ 2 + 1 := by rw [hg_eq]; exact h2g
  have h32 : 32 * L_A ^ 2 = 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 :=
    identidad_32_LA_sq_neg L_A (g.natAbs : ℤ) F ((A : ℤ) * (B : ℤ)) hAB_eq hg2_eq hL
  have hF2_ge2 : 2 ≤ F ^ 2 := by
    have hAB_pos : 1 ≤ (A : ℤ) * (B : ℤ) := by
      have : 1 ≤ A * B := by nlinarith
      exact_mod_cast this
    linarith
  exact contradiccion_32_LA_sq L_A F hF2_ge2 h32

/-- Corolario directo para la escala exacta de Nivel 3 (`F = (p : ℤ) ^ (2 * k1)` con `p` primo):
    cierra incondicionalmente la rama única `(1, 34, ε = +1)` de `N_* = 17, m_G = 145`
    para todo primo `p` y todo exponente `k1 : ℕ`. -/
theorem cierre_incondicional_mG145_F_eq_p_pow_2k1
    (g L_A : ℤ) (A B w1 w2 p k1 : ℕ)
    (hp : Nat.Prime p)
    (hp_odd : p % 2 = 1)
    (hcop_gF : Nat.Coprime g.natAbs (p ^ (2 * k1)))
    (hA_pos : 0 < A) (hB_pos : 0 < B)
    (hg_eq : (g.natAbs : ℤ) = (A : ℤ) ^ 2 - 34 * (B : ℤ) ^ 2)
    (hw1 : (w1 : ℤ) ^ 2 = (A : ℤ) ^ 2 - 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2)
    (hw2 : (w2 : ℤ) ^ 2 = (A : ℤ) ^ 2 + 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2)
    (hw1w2 : w1 * w2 = p ^ (2 * k1))
    (hL : L_A ^ 2 = (g.natAbs : ℤ) ^ 2 - 19584 * ((A : ℤ) * (B : ℤ)) ^ 2) :
    False := by
  set F : ℤ := ((p ^ (2 * k1) : ℕ) : ℤ)
  have hF_abs : F.natAbs = p ^ (2 * k1) := by simp [F]
  have hF_odd : F % 2 = 1 := by
    have hnat : (p ^ (2 * k1)) % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; norm_num
    have hz : (((p ^ (2 * k1) : ℕ) : ℤ) % 2) = 1 := by exact_mod_cast hnat
    exact hz
  exact cierre_rama_unica_mG145_potencia_prima g F L_A A B w1 w2 p (2 * k1)
    hp hF_odd (by rwa [hF_abs]) hF_abs hA_pos hB_pos hg_eq hw1 hw2 (by rwa [hF_abs]) hL

#print axioms cierre_incondicional_mG145_F_eq_p_pow_2k1

end CuadradosMagicos3x3.Nivel3.Seccion8_47.PellM145
