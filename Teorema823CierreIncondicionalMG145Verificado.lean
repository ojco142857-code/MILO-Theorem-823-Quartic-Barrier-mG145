import Teorema823CierreIncondicionalMG145

namespace MILO.Teorema823Verificado

open CuadradosMagicos3x3.Nivel3.Seccion8_47.PellM145

/-- **Motor 1:** Identidad cuártica exacta de la barrera negativa de `m_G = 145` y cotas
    explícitas para todo `F^2 ≥ 2` (`≤ -81`), todo `F^2 ≥ 9` (`≤ -8992`) y todo `F^2 ≥ 81`
    (escala `F = p^(2*k1) ≥ 9` con `p ≥ 3` primo impar y `k1 ≥ 1`: `≤ -925408`). -/
theorem identidad_cuartica_y_cota_negativa_823 (F : ℤ) :
    (32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 = -145 * (F ^ 2 - 2) ^ 2 - 258 * (F ^ 2 - 2) - 81) ∧
    (2 ≤ F ^ 2 → 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 ≤ -81) ∧
    (9 ≤ F ^ 2 → 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 ≤ -8992) ∧
    (81 ≤ F ^ 2 → 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 ≤ -925408) := by
  refine ⟨by ring, ?_, ?_, ?_⟩
  · intro h
    have hsq : 0 ≤ (F ^ 2 - 2) ^ 2 := sq_nonneg _
    nlinarith
  · intro h
    have hd : 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 =
        -145 * (F ^ 2 - 9) ^ 2 - 2288 * (F ^ 2 - 9) - 8992 := by ring
    have hsq : 0 ≤ (F ^ 2 - 9) ^ 2 := sq_nonneg _
    linarith
  · intro h
    have hd : 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 =
        -145 * (F ^ 2 - 81) ^ 2 - 23168 * (F ^ 2 - 81) - 925408 := by ring
    have hsq : 0 ≤ (F ^ 2 - 81) ^ 2 := sq_nonneg _
    linarith

/-- **Motor 2:** Exclusión elemental del exponente nulo `k1 = 0` (`F = 1`) bajo `A, B > 0`:
    si `w1 * w2 = 1` entonces `w1 = w2 = 1`, contradiciendo `w2^2 - w1^2 = 64 * A * B > 0`.
    Además, para todo primo impar `p` y todo `k1 ≥ 1`, se cumple `9 ≤ (p ^ (2 * k1) : ℤ)`. -/
theorem exclusion_exponente_cero_y_cota_F_823 :
    (∀ A B w1 w2 : ℕ, 0 < A → 0 < B →
      (w1 : ℤ) ^ 2 = (A : ℤ) ^ 2 - 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2 →
      (w2 : ℤ) ^ 2 = (A : ℤ) ^ 2 + 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2 →
      w1 * w2 = 1 → False) ∧
    (∀ p k1 : ℕ, Nat.Prime p → p % 2 = 1 → 1 ≤ k1 → 9 ≤ p ^ (2 * k1)) := by
  refine ⟨?_, ?_⟩
  · intro A B w1 w2 hA hB hw1 hw2 hmul
    have h1 : w1 = 1 := Nat.eq_one_of_mul_eq_one_right hmul
    have h2 : w2 = 1 := Nat.eq_one_of_mul_eq_one_left hmul
    rw [h1] at hw1; rw [h2] at hw2
    have hAB : 0 < (A : ℤ) * (B : ℤ) := by positivity
    linarith
  · intro p k1 hp hp_odd hk1
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ (2 * k1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Motor 3:** Generalización a todo exponente natural `e` (par o impar) y ambos signos de `F`,
    junto con la invariancia exacta bajo los cambios de signo `g ↦ -g` y `L_A ↦ -L_A`. -/
theorem generalizacion_todo_exponente_y_signos_823
    (g L_A : ℤ) (A B w1 w2 p e : ℕ) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hcop_gF : Nat.Coprime g.natAbs (p ^ e))
    (hA_pos : 0 < A) (hB_pos : 0 < B)
    (hg_eq : (g.natAbs : ℤ) = (A : ℤ) ^ 2 - 34 * (B : ℤ) ^ 2)
    (hw1 : (w1 : ℤ) ^ 2 = (A : ℤ) ^ 2 - 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2)
    (hw2 : (w2 : ℤ) ^ 2 = (A : ℤ) ^ 2 + 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2)
    (hw1w2 : w1 * w2 = p ^ e)
    (hL : L_A ^ 2 = (g.natAbs : ℤ) ^ 2 - 19584 * ((A : ℤ) * (B : ℤ)) ^ 2) :
    False := by
  set F : ℤ := σ * ((p ^ e : ℕ) : ℤ)
  have hF_abs : F.natAbs = p ^ e := by
    rcases hσ with rfl | rfl <;> simp [F]
  have hF_odd : F % 2 = 1 := by
    have hnat : (p ^ e) % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; norm_num
    have hz : (((p ^ e : ℕ) : ℤ) % 2) = 1 := by exact_mod_cast hnat
    rcases hσ with rfl | rfl
    · simpa [F] using hz
    · simp only [F, neg_one_mul]; omega
  exact cierre_rama_unica_mG145_potencia_prima g F L_A A B w1 w2 p e
    hp hF_odd (by rwa [hF_abs]) hF_abs hA_pos hB_pos hg_eq hw1 hw2 (by rwa [hF_abs]) hL

/-- **Motor 4:** Invariantes aritméticos de los coeficientes de la rama única `m_G = 145`
    (`145 = 5 * 29 = 1^2 + 12^2 = 8^2 + 9^2`, `19584 = 4896 * 4 = 2^7 * 3^2 * 17`,
    `19584 - 1024 = 128 * 145`) y caracterización exacta módulo `64`:
    `64 ∣ F^2 - 1 ↔ F % 32 = 1 ∨ F % 32 = 31`. -/
theorem invariantes_145_y_obstaculo_mod64_823 :
    (145 = 5 * 29 ∧ 145 = 1 ^ 2 + 12 ^ 2 ∧ 145 = 8 ^ 2 + 9 ^ 2 ∧
     19584 = 4896 * 4 ∧ 19584 = 2 ^ 7 * 3 ^ 2 * 17 ∧ 19584 - 1024 = 128 * 145) ∧
    (∀ F : ℤ, (64 : ℤ) ∣ F ^ 2 - 1 ↔ F % 32 = 1 ∨ F % 32 = 31) := by
  refine ⟨by norm_num, ?_⟩
  intro F
  set q : ℤ := F / 32
  set r : ℤ := F % 32
  have hF : F = 32 * q + r := by omega
  have hr : 0 ≤ r ∧ r < 32 := ⟨Int.emod_nonneg F (by decide), Int.emod_lt_of_pos F (by decide)⟩
  have hdecomp : F ^ 2 - 1 = 64 * (16 * q ^ 2 + q * r) + (r ^ 2 - 1) := by rw [hF]; ring
  constructor
  · rintro ⟨k, hk⟩
    have hr64 : (64 : ℤ) ∣ r ^ 2 - 1 := ⟨k - (16 * q ^ 2 + q * r), by linarith⟩
    rcases hr64 with ⟨m, hm⟩
    have hfin : ∀ x : Fin 32, (x.val * x.val) % 64 = 1 → x.val = 1 ∨ x.val = 31 := by decide
    have hmod : ((r.toNat : ℕ) * (r.toNat : ℕ)) % 64 = 1 := by
      have hto : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr.1
      have hm0 : 0 ≤ m := by nlinarith
      have hsq : r.toNat * r.toNat = 64 * m.toNat + 1 := by
        have hZ : ((r.toNat * r.toNat : ℕ) : ℤ) = ((64 * m.toNat + 1 : ℕ) : ℤ) := by
          push_cast; rw [hto, Int.toNat_of_nonneg hm0]; linarith
        exact Int.ofNat.inj hZ
      rw [hsq]; omega
    have hres : r.toNat = 1 ∨ r.toNat = 31 := hfin ⟨r.toNat, by omega⟩ hmod
    have hto : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr.1
    rcases hres with h1 | h31
    · left; omega
    · right; omega
  · rintro (h1 | h31)
    · exact ⟨16 * q ^ 2 + q * r, by rw [hdecomp, h1]; ring⟩
    · exact ⟨16 * q ^ 2 + q * r + 15, by rw [hdecomp, h31]; ring⟩

/-- **Motor 5:** Necesidad constructiva de las hipótesis:
    - Si se relaja `0 < B` (permitiendo `B = 0`): `(g, L_A, A, B, w1, w2, p, k1) = (1, 1, 1, 0, 1, 1, 3, 0)`
      satisface todas las ecuaciones del Teorema `#823`.
    - En `F = 1`, `32 * F^2 - 145 * (F^2 - 1)^2 = 32 > 0` (confirmando la necesidad de `F^2 ≥ 2`).
    - Si `F` es compuesto (`F = 15 = 3 * 5`), `w1 = 3 < w2 = 5` son coprimos con `w1 * w2 = 15`
      y `w1 ≠ 1` (confirmando la necesidad de primalidad de `p` en `coprime_mul_eq_prime_pow_of_lt`). -/
theorem necesidad_hipotesis_y_testigos_823 :
    ((1 : ℤ) = (1 : ℤ) ^ 2 - 34 * (0 : ℤ) ^ 2 ∧
     (1 : ℤ) ^ 2 = (1 : ℤ) ^ 2 - 32 * 1 * 0 - 34 * 0 ^ 2 ∧
     (1 : ℤ) ^ 2 = (1 : ℤ) ^ 2 + 32 * 1 * 0 - 34 * 0 ^ 2 ∧
     1 * 1 = 3 ^ (2 * 0) ∧
     (1 : ℤ) ^ 2 = (1 : ℤ) ^ 2 - 19584 * (1 * 0) ^ 2) ∧
    (32 * (1 : ℤ) ^ 2 - 145 * ((1 : ℤ) ^ 2 - 1) ^ 2 = 32) ∧
    (Nat.Coprime 3 5 ∧ 3 * 5 = 15 ∧ 3 < 5 ∧ 3 ≠ 1) := by
  refine ⟨by norm_num, by norm_num, ⟨by decide, by norm_num, by decide, by decide⟩⟩

/-- **Teorema Maestro del paquete #823:** Síntesis unificada del Teorema `#823`
    (`cierre_incondicional_mG145_F_eq_p_pow_2k1`) y sus cinco motores estructurales. -/
theorem teorema_823_maestro :
    (∀ (g L_A : ℤ) (A B w1 w2 p k1 : ℕ),
      Nat.Prime p → p % 2 = 1 → Nat.Coprime g.natAbs (p ^ (2 * k1)) →
      0 < A → 0 < B →
      (g.natAbs : ℤ) = (A : ℤ) ^ 2 - 34 * (B : ℤ) ^ 2 →
      (w1 : ℤ) ^ 2 = (A : ℤ) ^ 2 - 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2 →
      (w2 : ℤ) ^ 2 = (A : ℤ) ^ 2 + 32 * (A : ℤ) * (B : ℤ) - 34 * (B : ℤ) ^ 2 →
      w1 * w2 = p ^ (2 * k1) →
      L_A ^ 2 = (g.natAbs : ℤ) ^ 2 - 19584 * ((A : ℤ) * (B : ℤ)) ^ 2 → False) ∧
    (∀ F : ℤ, 81 ≤ F ^ 2 → 32 * F ^ 2 - 145 * (F ^ 2 - 1) ^ 2 ≤ -925408) ∧
    (∀ F : ℤ, (64 : ℤ) ∣ F ^ 2 - 1 ↔ F % 32 = 1 ∨ F % 32 = 31) ∧
    (32 * (1 : ℤ) ^ 2 - 145 * ((1 : ℤ) ^ 2 - 1) ^ 2 = 32 ∧ Nat.Coprime 3 5 ∧ 3 * 5 = 15) := by
  refine ⟨cierre_incondicional_mG145_F_eq_p_pow_2k1,
          fun F h => (identidad_cuartica_y_cota_negativa_823 F).2.2.2 h,
          invariantes_145_y_obstaculo_mod64_823.2,
          ⟨necesidad_hipotesis_y_testigos_823.2.1,
           necesidad_hipotesis_y_testigos_823.2.2.1,
           necesidad_hipotesis_y_testigos_823.2.2.2.1⟩⟩

#print axioms cierre_incondicional_mG145_F_eq_p_pow_2k1
#print axioms identidad_cuartica_y_cota_negativa_823
#print axioms exclusion_exponente_cero_y_cota_F_823
#print axioms generalizacion_todo_exponente_y_signos_823
#print axioms invariantes_145_y_obstaculo_mod64_823
#print axioms necesidad_hipotesis_y_testigos_823
#print axioms teorema_823_maestro

end MILO.Teorema823Verificado
