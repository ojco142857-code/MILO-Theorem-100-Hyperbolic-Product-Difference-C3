# Teorema #100 de MILO — Restricción del producto de diferencias en la rama c = 3

**Identificador Lean 4 / Lean 4 Identifier:** `restriccion_producto_diferencias_c3`  
**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia ([https://cuadradosmagicos3x3.com/](https://cuadradosmagicos3x3.com/))  
**Fecha / Date:** 11 de diciembre de 2026 (Honda, Tolima, `-05:00`)  
**Índice Maestro de MILO / Master Index:** Teorema `#100` (`FORMAL_N3/AuditoriaRamaC3_Seccion6_22.lean`, líneas 8–19, Sección 6.22, rama `c = 3` del Nivel 3 `N3`)  
**Verificación formal / Formal Verification:** Lean `4.36.0` + Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `EXIT_CODE = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar.

---

## Español — Resumen científico

En el problema del cuadrado mágico $3\times 3$ de cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas iguales a $3E$, 9 entradas distintas y primitivas), la rama `c = 3` del Nivel 3 (`N3`, centros triprimos $E = p^{2a} q^{2b} r^{2c}$) —cerrada incondicionalmente dentro de MILO— utiliza como bisagra algebraica la identidad hiperbólica de Brahmagupta–Fibonacci del **Teorema `#100`** (`restriccion_producto_diferencias_c3`):

> **Teorema `#100`:** Para cualesquiera enteros $R, I, T, K, A, B, d, Q, J \in \mathbb{Z}$, si $A = RT - IK$, $B = IT - RK$, $A^2 = d^2 Q^2$ y $B^2 = 4 d^2 J^2$, entonces:
> $$(R^2 - I^2)(T^2 - K^2) = d^2 (Q - 2J)(Q + 2J).$$

Este paquete autocontenido certifica el Teorema `#100` junto con **cuatro motores estructurales** y un **Teorema Maestro**:
1. **Motor 1 (`identidad_hiperbolica_y_dual_eliptica_100`):** puente simultáneo entre la identidad hiperbólica $(R^2 - I^2)(T^2 - K^2) = A^2 - B^2$, la norma gaussiana dual $(R^2 + I^2)(T^2 + K^2) = (RT + IK)^2 + B^2$, el acoplamiento $(RT + IK)^2 - A^2 = 4 R I T K$ y la transferencia exacta $d^2 \mid (R^2 - I^2)(T^2 - K^2)$.
2. **Motor 2 (`coprimalidad_y_paridad_factores_Q_2J_100`):** bajo $Q$ impar y $\gcd(Q, J) = 1$, demuestra $\operatorname{IsCoprime}(Q - 2J, Q + 2J)$, imparidad de ambos factores y la ley exacta módulo $8$: $(Q - 2J)(Q + 2J) \equiv 1 \pmod 8$ si $2 \mid J$, y $\equiv 5 \pmod 8$ si $J$ es impar.
3. **Motor 3 (`necesidad_hipotesis_y_colapso_degenerado_100`):** necesidad estricta de ambas hipótesis con contraejemplos explícitos $(Q, J) = (2, 1)$ y $(3, 3)$, más la caracterización exacta del colapso a cero: $(R^2 - I^2)(T^2 - K^2) = 0 \iff d = 0 \lor Q = \pm 2J$.
4. **Motor 4 (`testigos_aritmeticos_exactos_c3_100`):** tres testigos enteros exactos que cubren $J$ par ($105 = 1^2 \cdot 7 \cdot 15 \equiv 1 \pmod 8$), $J$ impar ($189 = 1^2 \cdot 27 \cdot 7 \equiv 5 \pmod 8$) y escala no trivial $d = 5$ ($2625 = 5^2 \cdot 7 \cdot 15$).

**Delimitación honesta del alcance:** Este paquete certifica incondicionalmente el Teorema `#100` y sus cuatro motores dentro de la rama `c = 3` de `N3`. **No** afirma el cierre global de `N3` ni la resolución del problema general `9/9` ($\omega(E) \ge 4$), ambos explícitamente abiertos.

---

## English — Scientific Summary

In the strictly positive $3\times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 equal magic sums $3E$, 9 distinct primitive entries), the `c = 3` branch of Level 3 (`N3`, triprime centers $E = p^{2a} q^{2b} r^{2c}$) relies on the hyperbolic Brahmagupta–Fibonacci restriction of **Theorem `#100`** (`restriccion_producto_diferencias_c3`):
$$(R^2 - I^2)(T^2 - K^2) = d^2 (Q - 2J)(Q + 2J)$$
whenever $A = RT - IK$, $B = IT - RK$, $A^2 = d^2 Q^2$, and $B^2 = 4 d^2 J^2$.

This self-contained package formally verifies Theorem `#100` together with four structural engines (hyperbolic/elliptic duality and $d^2$-transfer, coprimality and mod-8 arithmetic of $Q \pm 2J$, strict necessity of hypotheses via counterexamples and zero-collapse characterization, and three exact integer witnesses) plus a Master Theorem in Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, no `native_decide`, standard axioms only).

**Honest scope:** This package certifies Theorem `#100` and its structural extensions inside branch `c = 3` of `N3`. Both the global closure of `N3` and the general `9/9` problem ($\omega(E) \ge 4$) remain explicitly open.

---

## Contenido del paquete (12 archivos exactos)

| # | Archivo | Descripción |
|---:|---|---|
| 1 | `Articulo_Cientifico_Teorema_100.pdf` | Artículo científico compilado (A4, 3 pasadas MiKTeX, 0 errores) |
| 2 | `Articulo_Cientifico_Teorema_100.tex` | Fuente LaTeX del artículo científico |
| 3 | `Demostracion_Completa_Teorema_100.pdf` | Demostración paso a paso autocontenida (A4, 0 errores) |
| 4 | `Demostracion_Completa_Teorema_100.tex` | Fuente LaTeX de la demostración completa |
| 5 | `README.md` | Documentación científica bilingüe (Español / English) |
| 6 | `Teorema100RestriccionProductoDiferenciasC3.lean` | Extracto puro del Teorema `#100` |
| 7 | `Teorema100RestriccionProductoDiferenciasC3Verificado.lean` | Objetivo Lake con 4 motores y Teorema Maestro |
| 8 | `VERIFICACION_FINAL_LEAN.txt` | Dictamen final formal y tabla `#print axioms` |
| 9 | `verificacion_lean_registro.txt` | Salida íntegra de la compilación serial en Lean 4.36.0 |
| 10 | `lakefile.lean` | Configuración Lake sincronizada (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) |
| 11 | `lake-manifest.json` | Manifiesto Lake sincronizado (`«Teorema100RestriccionProductoDiferenciasC3»`) |
| 12 | `lean-toolchain` | Toolchain fijado (`leanprover/lean4:v4.36.0`) |

## Reproducción / Reproduction
```bash
lake build
```
