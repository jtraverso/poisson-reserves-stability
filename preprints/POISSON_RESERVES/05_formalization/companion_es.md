# Guía de la formalización

Reservas de Poisson para emparejamientos marcados · Juan Pablo Traverso Gianini · Preprint 1.0

Revisión congelada `10d06090f97a1b0be074efcdfdd79296c249807c`.

## Qué garantiza la prueba

El teorema 3.1 cubre toda red admisible y actividad no negativa para cada ley. La escala es la intensidad exacta de salida. En grado dos el déficit es al menos 0.091755 dividido por el número de bloques. El límite de ocho bloques da el extremo superior 58/553 para el numerador común. Su valor exacto sigue abierto.

Conviene leer el apéndice B antes de la sección 4.2. El condicionamiento conserva las marcas, respeta los rechazos y usa inyecciones fijas. Una vez disponible la cota de inclusión, la compresión preserva la intensidad. El modelo de dos bancos de la sección 6 tiene su propia ley. Con una fila su rango es uno.

## Cómo seguir la comparación del banco

La ecuación (7) carga el costo conjunto de los disparadores antes de tomar el producto de las normas de segundo momento. Véase `PoissonReserve/Paper1/GateAwareTransfer.lean`. El lema está en las fuentes congeladas y queda fuera de las consultas individuales de axiomas. La ecuación (8) aplica en tiempo uno `gateAwareCost_bound` de `PoissonReserve/Paper1/BankCharge.lean`. Lean cubre parámetros del banco desde 13. El artículo da una prueba directa para el rango necesario desde 167.

Lean usa 866 registros cálidos y 2208 rayos más el argumento de un bloque. Los 1938 registros y 2209 rayos de la sección 8 corresponden a un cálculo racional alternativo. Solo la primera partición interviene en la prueba formal.

En la proposición 7.4 el suceso se fija antes del muestreo. Ambos coeficientes usan el mismo resultado. Su combinación da una cota superior inferior a 0.000099537. El intervalo de la tabla 4 acota el mínimo del comparador de Poisson. Su evaluación por Taylor es una comprobación aritmética auxiliar.

## Reproducción de la auditoría formal

Extraiga `lean-source.zip` en Linux y ejecute lo siguiente desde su raíz con elan y las dependencias fijadas. La primera compilación requiere acceso a Mathlib.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build PoissonReserveSolution PoissonReserveChallenge PoissonReserve
python3 checks/audit.py
~~~

La ejecución 52134293688 usó caché de compilación. La auditoría comparó 23 tipos impresos íntegros y verificó las dependencias de axiomas de 120 declaraciones distintas. Los marcadores de la especificación Challenge quedan separados de la prueba importada por Solution. Consulte `lean.log` y `ledger.json`.

## Del artículo al código

Los nombres son relativos a PoissonReserve.Paper1, salvo R019 y R020, relativos a PoissonReserve.

| Ubicación | Declaración |
|---|---|
| 2.1, 2.2 Marginales exactas | `R019.markedRedirection_marginal_exact`, `R019.markedPath_marginal_nat` |
| Sec. 2.4 Techo marginal | `R020.markedArchitecture_poisson_optimum_91` |
| 3.1 Reserva universal | `paper1_main2` |
| 3.2 Intervalo universal | `WitnessP8Univ.optimal_common_constant_interval_univ` |
| 3.3 Grado dos | `Gamma2.physical_gamma2`, `Gamma2.gamma2_optimal` |
| Sec. 4.2 Transferencia | `rescue_from_auxiliary`, `redirection_from_auxiliary` |
| (7) Compuertas | `markedPath_gate_aware_comparison` |
| (8) Cargo del banco | `gateAwareCost_bound` |
| 4.1 Contracción | `contraction_principle`, `uniform_contraction` |
| Sec. 4.5 Ventana cálida | `WarmMerge2.warm_obligation2`, `SectionFour.warmTreeUsedRecords` |
| Sec. 4.6 Puente finito | `RayCert.finiteBridge`, `SectionFour.finiteBridgeRows_interval_count` |
| 4.2 Reserva óptima | `rescue27_exact_reserve`, `redirection27_exact_reserve`, `twoBlockOptimalReserve_isGreatest` |
| Sec. 5 Testigo y límite | `WitnessP8.aux_degree_two_exact`, `WitnessP8.witness_normalized_tendsto` |
| 6.1 Dos bancos | `TwoBanks.twoBank_uniform_optimal`, `TwoBanks.twoBank_adaptive_reserve`, `LP.lp_exact` |
| 7.1 Sobrecarga | `FactorialReserve.overload` |
| 7.2 Composición | `composed_binomial_moment`, `futureLoad_adaptive_budget`, `composed_common_rate_moment` |
| 7.3 Cargas ponderadas | `FactorialReserve.weighted_load`, `FactorialReserve.weighted_load_lt_poisson` |
| Sec. 7.3 Un coeficiente | `weighted_example_r3` |
| 7.4 Dos coeficientes | `WeightedPair.eventBound`, `WeightedPair.combine`, `weighted_example_pair` |
| Sec. 7 Ciclo | `exists_network_48_192`, `cycle_overload`, `cycle_composition`, `cycle_weighted` |
| B.2, B.3 Ley de entrada | `R019.markedJoint_factorization`, `R019.inputLaw_inclusion_formula`, `R019.markedJoint_conditional_independence` |
| B.4 Una arista | `R019.markedInput_formula4_given_P` |
| B.5 Comparación | `R019.marked_bank_requirement_density_domination` |
| (B.4) Masa exacta | `marked_bank_exact`, `physicalRequirement_exact_mass` |
