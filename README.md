# Antihydra — Lean 4 Formalization (Pure Core, No Mathlib)

Formalización en **Lean 4 puro** (sin Mathlib, sin `sorry`, sin `native_decide`) de la máquina de Turing de 6 estados y 2 símbolos **Antihydra** (`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`).

> **Nota de rigor:** Este repositorio **no** demuestra la conjetura abierta de no-parada de Antihydra. Lo que sí prueba de forma completamente verificada en el kernel de Lean 4 es la reducción exacta desde la máquina real en cinta vacía hasta una condición puramente 3-ádica lo más débil posible, el lado inverso (parada exacta al primer descenso), leyes modulares y familias infinitas con rachas de ceros, y un certificado paso a paso para los primeros 100 pasos pares.

## Contenido del repositorio

| Archivo | Líneas | Qué demuestra |
|---|---:|---|
| `Antihydra.lean` | 2,059 | Bloques 1–9 (50 teoremas): máquina de 6 estados, arranque `blankConfig → C(2, 8)` en 58 pasos, bisimulación exacta con `stepZ`, puente 2-ádico ↔ 3-ádico `v_3(w_{m+1} - 1) = r_m`, fórmulas cuadráticas exactas de frontera (`3k² + 9k` parada y `3k² + 12k + 11` rebote), parada al primer descenso (`antihydra_first_drop_halts`), conexión completa con `iterEven` / `sumV3` y cierre condicional **`antihydra_never_halts_of_v3_excess_at_ge3`**. |
| `AntihydraBounds.lean` | 519 | Bloques 1–4: caracterizaciones modulares exactas `evenStepR w = 0 ↔ w % 4 = 0`, `r ≥ k ↔ 3w % 2^(k+1) = 2` y `r = k ↔ 3w % 2^(k+2) = 2 + 2^(k+1)` (`k ≥ 1`), cotas de crecimiento (`2^r ≤ 3w/2 - 1`, `3^r ≤ w' - 1`), acoplamiento consecutivo (`r_{m+1} ≥ 1 ↔ (3^(r_m+1) * q) % 4 = 3`) y familia infinita `w = 2^(d+1) * m` con `sumR d w = sumV3 d w = 0`. |
| `AntihydraCert100.lean` | 511 | Certificado paso a paso en el kernel (sin `native_decide`) para `m ≤ 100` pasos pares desde `w_0 = 12`: `iterEven m 12`, `sumR 100 12 = 93 ≤ 200`, `a_100 = 109`, `evenTime 100 12 = 193` y `∀ m ≤ 100, sumR m 12 ≤ 2 * m`. |
| `gen_cert.py` | — | Generador en Python que emite `AntihydraCert<N>.lean` para cualquier horizonte `N`. |

## Teorema principal de reducción (`Antihydra.lean`)

```lean
theorem antihydra_never_halts_of_v3_excess_at_ge3
    (h : ∀ k, v3 (iterEven (k + 1) 12 - 1) ≥ 3 →
      sumLoss3 (k + 1) 12 ≤ sumGain3 (k + 1) 12 + 1) :
    ∀ K, runTM K blankConfig ≠ none
```

En los pasos donde `v_3(w_{k+1} - 1) ∈ {0, 1, 2}`, la desigualdad se preserva automáticamente, por lo que basta acotar el exceso acumulado únicamente en los pasos perdedores (`v_3 ≥ 3`).

## Verificación local

No requiere Lake ni Mathlib, solo `lean`:

```bash
lean Antihydra.lean
lean AntihydraBounds.lean
lean AntihydraCert100.lean
```

Para generar un certificado hasta un horizonte `N` distinto (por ejemplo `N = 500`):

```bash
python3 gen_cert.py 500
lean AntihydraCert500.lean
```
