import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Teorema #100 del Índice Maestro de MILO — Extracto puro (`restriccion_producto_diferencias_c3`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/AuditoriaRamaC3_Seccion6_22.lean`, líneas 8–19 (Sección 6.22, rama `c = 3` de `N3`).

Enunciado:
Para cualesquiera enteros `R, I, T, K, A, B, d, Q, J ∈ ℤ`, si
`A = R * T - I * K`, `B = I * T - R * K`, `A² = d² * Q²` y `B² = 4 * d² * J²`,
entonces:
  `(R² - I²) * (T² - K²) = d² * ((Q - 2 * J) * (Q + 2 * J))`.
-/

namespace CuadradosMagicos3x3.Nivel3

theorem restriccion_producto_diferencias_c3
    (R I T K A B d Q J : ℤ)
    (hA : A = R * T - I * K) (hB : B = I * T - R * K)
    (hA2 : A ^ 2 = d ^ 2 * Q ^ 2) (hB2 : B ^ 2 = 4 * d ^ 2 * J ^ 2) :
    (R ^ 2 - I ^ 2) * (T ^ 2 - K ^ 2) =
      d ^ 2 * ((Q - 2 * J) * (Q + 2 * J)) := by
  calc
    (R ^ 2 - I ^ 2) * (T ^ 2 - K ^ 2) = A ^ 2 - B ^ 2 := by
      rw [hA, hB]
      ring
    _ = d ^ 2 * Q ^ 2 - 4 * d ^ 2 * J ^ 2 := by rw [hA2, hB2]
    _ = _ := by ring

#print axioms restriccion_producto_diferencias_c3

end CuadradosMagicos3x3.Nivel3
