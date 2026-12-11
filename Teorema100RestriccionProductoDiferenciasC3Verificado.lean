import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Teorema100RestriccionProductoDiferenciasC3

/-!
# Teorema #100 de MILO — Restricción del producto de diferencias en la rama c = 3 (`restriccion_producto_diferencias_c3`)
# Objetivo Lake verificado con los 4 motores estructurales y Teorema Maestro

Proyecto MILO — Cuadrados Mágicos de Cuadrados Perfectos 3×3 (dominio estrictamente positivo +z² > 0).
Rama `c = 3` del Nivel 3 (`N3`, centros triprimos `E = p^{2a} q^{2b} r^{2c}`), Sección 6.22.
-/

namespace CuadradosMagicos3x3.Nivel3

/-- **Motor 1 — Identidad hiperbólica, dual elíptica (Brahmagupta–Fibonacci) y transferencia de `d²`:**
Para cualesquiera `R, I, T, K, A, B, d, Q, J ∈ ℤ` bajo las hipótesis del Teorema `#100`:
1. Identidad hiperbólica exacta: `(R² - I²)(T² - K²) = A² - B² = d²(Q - 2J)(Q + 2J)`;
2. Identidad elíptica dual (norma gaussiana): `(R² + I²)(T² + K²) = (R*T + I*K)² + B²`;
3. Acoplamiento exacto entre norma y diferencia: `(R*T + I*K)² - A² = 4*R*I*T*K`;
4. Transferencia de divisibilidad cuadrática: `d² ∣ (R² - I²)(T² - K²)`. -/
theorem identidad_hiperbolica_y_dual_eliptica_100
    (R I T K A B d Q J : ℤ)
    (hA : A = R * T - I * K) (hB : B = I * T - R * K)
    (hA2 : A ^ 2 = d ^ 2 * Q ^ 2) (hB2 : B ^ 2 = 4 * d ^ 2 * J ^ 2) :
    ((R ^ 2 - I ^ 2) * (T ^ 2 - K ^ 2) = d ^ 2 * ((Q - 2 * J) * (Q + 2 * J))) ∧
    ((R ^ 2 + I ^ 2) * (T ^ 2 + K ^ 2) = (R * T + I * K) ^ 2 + B ^ 2) ∧
    ((R * T + I * K) ^ 2 - A ^ 2 = 4 * R * I * T * K) ∧
    (d ^ 2 ∣ (R ^ 2 - I ^ 2) * (T ^ 2 - K ^ 2)) := by
  have h100 := restriccion_producto_diferencias_c3 R I T K A B d Q J hA hB hA2 hB2
  refine ⟨h100, ?_, ?_, ?_⟩
  · rw [hB]; ring
  · rw [hA]; ring
  · exact ⟨(Q - 2 * J) * (Q + 2 * J), h100⟩

private lemma sq_mod_8_of_odd_100 (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  set q := x / 8
  have hdiv : x = 8 * q + x % 8 := by omega
  have hcases : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases hcases with h | h | h | h
  · have : x ^ 2 = 8 * (8 * q ^ 2 + 2 * q) + 1 := by rw [hdiv, h]; ring
    omega
  · have : x ^ 2 = 8 * (8 * q ^ 2 + 6 * q + 1) + 1 := by rw [hdiv, h]; ring
    omega
  · have : x ^ 2 = 8 * (8 * q ^ 2 + 10 * q + 3) + 1 := by rw [hdiv, h]; ring
    omega
  · have : x ^ 2 = 8 * (8 * q ^ 2 + 14 * q + 6) + 1 := by rw [hdiv, h]; ring
    omega

/-- **Motor 2 — Coprimalidad, imparidad y congruencia módulo 8 de los factores `Q ± 2J`:**
Si `Q` es impar (`Q % 2 = 1`) y `IsCoprime Q J`, entonces:
1. `IsCoprime (Q - 2 * J) (Q + 2 * J)`;
2. Ambos factores son impares (`(Q - 2 * J) % 2 = 1 ∧ (Q + 2 * J) % 2 = 1`);
3. El producto satisface `((Q - 2 * J) * (Q + 2 * J)) % 4 = 1`;
4. Ley fina módulo 8: si `J % 2 = 0` entonces `((Q - 2 * J) * (Q + 2 * J)) % 8 = 1`, y si
   `J % 2 = 1` entonces `((Q - 2 * J) * (Q + 2 * J)) % 8 = 5`. -/
theorem coprimalidad_y_paridad_factores_Q_2J_100
    (Q J : ℤ) (hQ_odd : Q % 2 = 1) (hcop : IsCoprime Q J) :
    IsCoprime (Q - 2 * J) (Q + 2 * J) ∧
    ((Q - 2 * J) % 2 = 1 ∧ (Q + 2 * J) % 2 = 1) ∧
    (((Q - 2 * J) * (Q + 2 * J)) % 4 = 1) ∧
    (J % 2 = 0 → ((Q - 2 * J) * (Q + 2 * J)) % 8 = 1) ∧
    (J % 2 = 1 → ((Q - 2 * J) * (Q + 2 * J)) % 8 = 5) := by
  have h2Q : IsCoprime (2 : ℤ) Q := ⟨(1 - Q) / 2, 1, by omega⟩
  obtain ⟨a, b, hab⟩ := h2Q.symm.mul_right hcop
  have hQleft : IsCoprime Q (Q - 2 * J) := by
    refine ⟨a + b, -b, ?_⟩
    calc (a + b) * Q + -b * (Q - 2 * J) = a * Q + b * (2 * J) := by ring
      _ = 1 := hab
  have h2left : IsCoprime (2 : ℤ) (Q - 2 * J) := ⟨(1 - (Q - 2 * J)) / 2, 1, by omega⟩
  obtain ⟨x, y, hxy⟩ := h2left.mul_left hQleft
  have hcop_pm : IsCoprime (Q - 2 * J) (Q + 2 * J) := by
    refine ⟨y + x, x, ?_⟩
    calc (y + x) * (Q - 2 * J) + x * (Q + 2 * J) = x * (2 * Q) + y * (Q - 2 * J) := by ring
      _ = 1 := hxy
  have hprod : (Q - 2 * J) * (Q + 2 * J) = Q ^ 2 - 4 * J ^ 2 := by ring
  have hQ8 := sq_mod_8_of_odd_100 Q hQ_odd
  have hmod4 : ((Q - 2 * J) * (Q + 2 * J)) % 4 = 1 := by rw [hprod]; omega
  have hmod8_even : J % 2 = 0 → ((Q - 2 * J) * (Q + 2 * J)) % 8 = 1 := by
    intro hJ0
    set qJ := J / 2
    have hJ : J = 2 * qJ := by omega
    have h4J2 : 4 * J ^ 2 = 8 * (2 * qJ ^ 2) := by rw [hJ]; ring
    rw [hprod, h4J2]; omega
  have hmod8_odd : J % 2 = 1 → ((Q - 2 * J) * (Q + 2 * J)) % 8 = 5 := by
    intro hJ1
    have hJ8 := sq_mod_8_of_odd_100 J hJ1
    rw [hprod]; omega
  exact ⟨hcop_pm, ⟨by omega, by omega⟩, hmod4, hmod8_even, hmod8_odd⟩

/-- **Motor 3 — Necesidad estricta de las hipótesis y caracterización del colapso degenerado:**
1. Contraejemplo a la omisión de `Q` impar: `(Q, J) = (2, 1)` es coprimo, pero `¬ IsCoprime (2 - 2*1) (2 + 2*1)` (ambos múltiplos de 4);
2. Contraejemplo a la omisión de `IsCoprime Q J`: `(Q, J) = (3, 3)` tiene `Q` impar, pero `¬ IsCoprime (3 - 2*3) (3 + 2*3)` (ambos múltiplos de 3);
3. Caracterización exacta del colapso a cero bajo el Teorema `#100`:
   `(R² - I²)(T² - K²) = 0 ↔ d = 0 ∨ Q = 2*J ∨ Q = -2*J`. -/
theorem necesidad_hipotesis_y_colapso_degenerado_100 :
    (IsCoprime (2 : ℤ) 1 ∧ ¬ IsCoprime ((2 : ℤ) - 2 * 1) ((2 : ℤ) + 2 * 1)) ∧
    ((3 : ℤ) % 2 = 1 ∧ ¬ IsCoprime ((3 : ℤ) - 2 * 3) ((3 : ℤ) + 2 * 3)) ∧
    (∀ (R I T K A B d Q J : ℤ),
      A = R * T - I * K → B = I * T - R * K →
      A ^ 2 = d ^ 2 * Q ^ 2 → B ^ 2 = 4 * d ^ 2 * J ^ 2 →
      ((R ^ 2 - I ^ 2) * (T ^ 2 - K ^ 2) = 0 ↔ d = 0 ∨ Q = 2 * J ∨ Q = -(2 * J))) := by
  refine ⟨⟨⟨1, -1, by norm_num⟩, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · rintro ⟨u, v, huv⟩; omega
  · rintro ⟨u, v, huv⟩; omega
  · intro R I T K A B d Q J hA hB hA2 hB2
    have h100 := restriccion_producto_diferencias_c3 R I T K A B d Q J hA hB hA2 hB2
    rw [h100]
    constructor
    · intro h0
      rcases mul_eq_zero.mp h0 with hd2 | hpm
      · left; exact sq_eq_zero_iff.mp hd2
      · rcases mul_eq_zero.mp hpm with hm | hp
        · right; left; linarith
        · right; right; linarith
    · rintro (rfl | rfl | rfl) <;> ring

/-- **Motor 4 — Tres testigos aritméticos exactos de consistencia (casos `J` par, `J` impar y escala `d = 5`):**
1. Testigo 1 (`d = 1, Q = 11, J = 2`, `J` par): `(R,I,T,K) = (3,2,5,2)`, `A = 11`, `B = 4`, producto `105 = 1² · 7 · 15 ≡ 1 (mod 8)`, `IsCoprime 7 15`;
2. Testigo 2 (`d = 1, Q = 17, J = -5`, `J` impar): `(R,I,T,K) = (5,2,5,4)`, `A = 17`, `B = -10`, producto `189 = 1² · 27 · 7 ≡ 5 (mod 8)`, `IsCoprime 27 7`;
3. Testigo 3 (`d = 5, Q = 11, J = 2`, escala no trivial): `(R,I,T,K) = (15,10,5,2)`, `A = 55`, `B = 20`, producto `2625 = 5² · 7 · 15`, `25 ∣ 2625`. -/
theorem testigos_aritmeticos_exactos_c3_100 :
    (((3 : ℤ) ^ 2 - 2 ^ 2) * (5 ^ 2 - 2 ^ 2) = 1 ^ 2 * ((11 - 2 * 2) * (11 + 2 * 2)) ∧
      ((11 : ℤ) - 2 * 2) * (11 + 2 * 2) = 105 ∧ IsCoprime (7 : ℤ) 15) ∧
    (((5 : ℤ) ^ 2 - 2 ^ 2) * (5 ^ 2 - 4 ^ 2) = 1 ^ 2 * ((17 - 2 * (-5)) * (17 + 2 * (-5))) ∧
      ((17 : ℤ) - 2 * (-5)) * (17 + 2 * (-5)) = 189 ∧ IsCoprime (27 : ℤ) 7) ∧
    (((15 : ℤ) ^ 2 - 10 ^ 2) * (5 ^ 2 - 2 ^ 2) = 5 ^ 2 * ((11 - 2 * 2) * (11 + 2 * 2)) ∧
      ((15 : ℤ) ^ 2 - 10 ^ 2) * (5 ^ 2 - 2 ^ 2) = 2625 ∧ (25 : ℤ) ∣ 2625) := by
  refine ⟨⟨by norm_num, by norm_num, ⟨-2, 1, by norm_num⟩⟩,
          ⟨by norm_num, by norm_num, ⟨-1, 4, by norm_num⟩⟩,
          ⟨by norm_num, by norm_num, ⟨105, by norm_num⟩⟩⟩

/-- **Teorema Maestro — Teorema #100 de MILO (`restriccion_producto_diferencias_c3`):**
Unifica el Teorema `#100` (`restriccion_producto_diferencias_c3`) con sus cuatro motores
estructurales: puente hiperbólico–elíptico y transferencia de `d²`, coprimalidad y aritmética
módulo 8 de `Q ± 2J`, necesidad de hipótesis con caracterización del colapso degenerado, y
los tres testigos aritméticos exactos. -/
theorem teorema_100_maestro_restriccion_producto_diferencias_c3
    (R I T K A B d Q J : ℤ)
    (hA : A = R * T - I * K) (hB : B = I * T - R * K)
    (hA2 : A ^ 2 = d ^ 2 * Q ^ 2) (hB2 : B ^ 2 = 4 * d ^ 2 * J ^ 2)
    (hQ_odd : Q % 2 = 1) (hcop : IsCoprime Q J) :
    ((R ^ 2 - I ^ 2) * (T ^ 2 - K ^ 2) = d ^ 2 * ((Q - 2 * J) * (Q + 2 * J))) ∧
    ((R ^ 2 + I ^ 2) * (T ^ 2 + K ^ 2) = (R * T + I * K) ^ 2 + B ^ 2) ∧
    (d ^ 2 ∣ (R ^ 2 - I ^ 2) * (T ^ 2 - K ^ 2)) ∧
    IsCoprime (Q - 2 * J) (Q + 2 * J) ∧
    (((Q - 2 * J) * (Q + 2 * J)) % 4 = 1) ∧
    ((R ^ 2 - I ^ 2) * (T ^ 2 - K ^ 2) = 0 ↔ d = 0 ∨ Q = 2 * J ∨ Q = -(2 * J)) := by
  have ⟨h1, h2, _, h4⟩ := identidad_hiperbolica_y_dual_eliptica_100 R I T K A B d Q J hA hB hA2 hB2
  have ⟨hcop_pm, _, hmod4, _, _⟩ := coprimalidad_y_paridad_factores_Q_2J_100 Q J hQ_odd hcop
  have ⟨_, _, hcol⟩ := necesidad_hipotesis_y_colapso_degenerado_100
  exact ⟨h1, h2, h4, hcop_pm, hmod4, hcol R I T K A B d Q J hA hB hA2 hB2⟩

#print axioms restriccion_producto_diferencias_c3
#print axioms identidad_hiperbolica_y_dual_eliptica_100
#print axioms coprimalidad_y_paridad_factores_Q_2J_100
#print axioms necesidad_hipotesis_y_colapso_degenerado_100
#print axioms testigos_aritmeticos_exactos_c3_100
#print axioms teorema_100_maestro_restriccion_producto_diferencias_c3

end CuadradosMagicos3x3.Nivel3
