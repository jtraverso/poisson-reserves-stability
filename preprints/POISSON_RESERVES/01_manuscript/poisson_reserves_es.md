# Reservas de Poisson para emparejamientos marcados en redes de bloques $K_{3,2}$

**Juan Pablo Traverso Gianini** · Investigador independiente, Santiago, Chile · jtraverso@gmail.com · ORCID 0009-0003-6068-4096

**Preprint 1.0 · 27 de diciembre de 2026** · [DOI 10.5281/zenodo.25700866](https://doi.org/10.5281/zenodo.25700866)

### Resumen

Un emparejamiento aleatorio tiene marcas prescritas y aristas rechazadas. ¿Cuánto podemos ahorrar en cada momento factorial si conservamos las marcas y respetamos los rechazos? Estudiamos dos reglas de continuación, redirección y rescate, para una ley conjunta prescrita de las marcas y un emparejamiento perfecto uniforme llamado banco. La red consta de $s$ copias de $K_{3,2}$ con columnas privadas y cada fila en uno o dos bloques. Para todo banco de orden par al menos seis que contenga la red, demostramos que ambas reglas mejoran la cota de Poisson en grado $j\le 2s$ por el factor $\prod_{a=0}^{j-1}(1-0.091755a/s)$. La cota usa las marginales exactas de salida para toda actividad no negativa y todo tiempo en $[0,1]$. Un argumento de contracción da la cota inferior. Un ejemplo de ocho bloques con aristas de correlación positiva limita la constante común a $58/553$. Determinamos la reserva exacta para dos bloques sobre ocho vértices del banco. Para dos bancos compartidos damos una cota uniforme óptima bajo una condición de positividad. Además combinamos dos coeficientes para acotar por $10^{-4}$ una probabilidad de sobrecarga ponderada en un ejemplo de $48$ bloques.

**Clasificación matemática 2020.** Principal 60C05, 05C70. Secundaria 60E15, 68V20.

**Palabras clave.** Emparejamientos aleatorios, comparación de Poisson, momentos factoriales, dependencia negativa, bloques bipartitos, cálculo certificado, verificación formal.

## 1. Introducción

Dos aristas disjuntas pueden aparecer juntas en un emparejamiento aleatorio con mayor frecuencia de lo que predice el producto de sus marginales. ¿Podemos mejorar la cota de Poisson al sumar sobre todos los pares, uniformemente en los pesos de las aristas? Planteamos la misma pregunta en cada grado.

Sea $M$ un emparejamiento aleatorio de un grafo finito y escribamos $p_e=\mathbb P(e\in M)$. Para actividades $w_e\ge0$, el polinomio de inclusión

$$
\mathbb E\prod_{e\in M}(1+zw_e)=\sum_{j\ge0}J_j(w)z^j
$$

tiene coeficientes $J_j(w)=\sum_{|S|=j}\mathbb P(S\subseteq M)\prod_{e\in S}w_e$. Escribamos $\Lambda=\sum_ep_ew_e$. Los recuentos de Poisson independientes de medias $p_e$ dan la función generadora $\exp(z\Lambda)$, cuyo coeficiente de grado $j$ es $\Lambda^j/j!$. Buscamos la *comparación de Poisson coeficiente a coeficiente* $j!J_j(w)\le\Lambda^j$ para todo $j$ y toda $w\ge0$.

Una razón para considerar todas las actividades es que podemos tomar $w'_e=e^{tw_e}-1$ para $t\ge0$. Entonces $\mathbb E\,e^{t\sum_{e\in M}w_e}=\sum_jJ_j(w')$. Al sumar la comparación, este momento exponencial queda acotado por el de recuentos de Poisson independientes con las mismas medias. Se obtiene la forma de la cota de Chernoff basada en momentos de productos [17]. Para emparejamientos perfectos uniformes, [22] estudia la comparación de productos a escala uno.

Medimos el ahorro en cada grado mediante un único número $\gamma$, la *reserva*. Para $\gamma\ge0$ definimos

$$
C_j(\gamma)=\prod_{a=0}^{j-1}(1-a\gamma),\qquad C_0(\gamma)=C_1(\gamma)=1.\tag{1}
$$

Una ley tiene reserva $\gamma$ hasta el rango $n$ si $j!J_j(w)\le\Lambda^jC_j(\gamma)$ para $0\le j\le n$ y toda $w\ge0$, y $J_j\equiv0$ para $j>n$. Por ejemplo, $C_j(1/N)$ es el perfil de momentos factoriales de una ley binomial de $N$ ensayos. En grados cero y uno siempre hay igualdad. En grado dos la cota es $2J_2(w)\le(1-\gamma)\Lambda^2$. Por tanto podemos pedir una reserva positiva incluso cuando algunos pares de aristas presentan correlación positiva.

Consideremos una red de $s$ copias de $K_{3,2}$. Cada bloque tiene tres filas y dos columnas privadas. Una fila solicita uno o dos bloques. La entrada consta de un emparejamiento perfecto uniforme $T$, el *banco*, y un emparejamiento marcado $P$ con la ley conjunta del apéndice B. Una fila ociosa en el bloque elegido puede pasar al otro bloque. Esta *redirección* también activa filas privadas ociosas. Al terminar, una fila cuya primera opción rechazó el banco puede tener una segunda opción. Llamamos *rescate* a este paso. Ambas trayectorias son crecientes, contienen $P$ y evitan $T\setminus P$. Denotamos por $R_h$ y $Q_\lambda$ los emparejamientos en tiempos $h$ y $\lambda$.

> **Teorema principal** (teoremas 3.1 y 3.2). Para toda red admisible de $s\ge1$ bloques, todo banco sobre $d+1$ vértices que contenga los vértices físicos, con $d$ impar y $d\ge5$, todo $h,\lambda\in[0,1]$ y todo grado $j\le2s$, tanto $R_h$ como $Q_\lambda$ tienen reserva

$$
\frac{\bar g}{s},\qquad \bar g=\frac{18351}{200000}=0.091755,
$$

medida con sus marginales exactas. La constante común óptima $g^\ast$ satisface $\bar g\le g^\ast\le58/553$. <!-- end -->

La comparación sin atlas da $1/(91s)$ (sección 8). El teorema 3.1 multiplica esta reserva por más de ocho y alcanza aproximadamente el $87.5\%$ de la cota superior (tabla 1).

**Tabla 1.** Constantes comunes con normalización $g/s$. La última fila da una cota superior redondeada hacia arriba.

| Cota | $g$ | Decimal | % de $58/553$ | Fuente |
|---|---|---|---|---|
| Uniforme sin atlas | $1/91$ | $0.010989$ | 10.5 | Sección 8 |
| Reserva actual | $18351/200000$ | $0.091755$ | 87.5 | Teorema 3.1 |
| Testigo de grado dos (cota superior) | $58/553$ | $0.104883$ | 100 | Teorema 3.2 |

La cota superior proviene del grado dos. Para la ley de redirección sin reparar $V_h$, la reserva de grado dos $58/(553s)$ vale en toda red (proposición 3.3), con igualdad para $V_1$ en un soporte de dieciséis aristas en un árbol de ocho bloques. En esa red, la ley marcada $R_1$ se aproxima a $V_1$ al crecer el banco, lo que da $g^\ast\le58/553$. Queda abierto si los grados superiores fuerzan una constante menor.

Para la cota inferior primero trasladamos la actividad a un emparejamiento. Comparamos ambas leyes con un arreglo más sencillo de probabilidades de inclusión. Para $s\ge48$ acotamos sus momentos condicionales sucesivos por un producto. Cada factor proviene de una desigualdad cuadrática sobre las aristas restantes tras fijar parte del emparejamiento. Una colección finita de certificados racionales, el *atlas*, cubre las densidades de soporte y los rangos posibles.

Para $s<48$ comparamos directamente el producto con la cota exigida. Llamamos *puente finito* a esta comparación. Falla en una red de dos bloques con banco de ocho vértices, aunque allí la reserva deseada se cumple con holgura. Las probabilidades exactas de pares dan la mayor reserva común para esos parámetros (teorema 4.2).

También importa la distribución de la actividad. Para bloques estrella con dos bancos compartidos la reserva uniforme $(d-s)/(s(d-1))$ es óptima bajo una condición de positividad. Repartir la actividad entre tipos puede dar una reserva estrictamente mayor. En el modelo original, consideremos un conjunto fijo de $48$ aristas en un ciclo de $48$ bloques. Por el teorema 3.1, la probabilidad de al menos $26$ aciertos es inferior a $2\cdot10^{-4}$. Tanto la cota de Poisson como la de reserva $1/(91s)$ superan ese presupuesto.

La sección 8 describe las pruebas en Lean y los cálculos racionales. El apéndice A identifica las declaraciones correspondientes.

### 1.1. Relación con trabajos anteriores

Para un emparejamiento perfecto uniforme, [22] caracteriza los conjuntos marcados que admiten la comparación completa de productos de Poisson a escala uno. También realiza marginales menores prescritas por eliminación independiente y determina el máximo tamaño esperado de un emparejamiento parcial bajo la comparación cuando todos los emparejamientos perfectos tienen el mismo número esperado de aciertos. De [22] solo usamos las masas de inclusión de un emparejamiento perfecto uniforme. Aquí debemos continuar una muestra prescrita, respetar los rechazos y usar las marginales exactas de salida. Exigimos un ahorro en cada grado $j\ge2$ hasta el rango indicado. En nuestra comparación, la escala uno corresponde a $\gamma=0$.

¿Por qué fallan los argumentos usuales de dependencia negativa? Si $\mathbb P(S\subseteq M)\le\prod_{e\in S}p_e$ para todo $S$, condición de correlación negativa del redondeo dependiente [6, 17], entonces $J_j(w)$ se acota por la función simétrica elemental de orden $j$ de los números $p_ew_e$, y la desigualdad de Maclaurin da la reserva $1/|E|$. Si $z\mapsto\mathbb E\prod_{e\in M}(1+zw_e)$ solo tiene raíces reales para toda $w\ge0$, como en las leyes fuertemente Rayleigh [1], sus coeficientes son funciones simétricas elementales de números no negativos [19] y las desigualdades de Newton dan la reserva $1/n$, donde $n$ es el tamaño máximo de $M$. Lo mismo ocurre si el polinomio generador homogeneizado es lorentziano, pues sus coeficientes son ultralogcóncavos [2, 10]. Para el tamaño de un emparejamiento aleatorio con exclusión dura, la realidad de las raíces es el teorema de Heilmann y Lieb [8].

El testigo de la sección 5 descarta las tres explicaciones. En sus dieciséis aristas elegidas se tiene $2J_2^{V_1}(w)=\Lambda^2(1-29/2212)$, mientras que cada propiedad implicaría $2J_2\le\Lambda^2(1-1/16)$. Por el límite de la prueba del teorema 3.2, lo mismo vale para $R_1$ cuando $d$ es grande. En particular, algunos pares presentan correlación positiva. Nuestra reserva es menor que la reserva $1/(2s)$ de una ley fuertemente Rayleigh de rango $2s$.

El redondeo dependiente construye emparejamientos y asignaciones con marginales prescritas y correlación negativa [6, 4]. Su forma fuerte da un déficit de factor constante $\mathbb E[X_eX_f]\le c\,x_ex_f$, $c<1$, para pares de aristas incidentes en un vértice [7]. Esta afirmación es de grado dos y una reserva controla todos los grados. El redondeo en línea y en dos etapas conserva decisiones irrevocables previas [14, 20], y los métodos de resolución de conflictos controlan la supervivencia condicional de cada elemento [5, 16]. Las medidas fuertemente Rayleigh y sus propiedades de clausura dan dependencia negativa y concentración para muchas leyes [1, 18]. Las distribuciones de exclusión dura realizan marginales interiores al politopo de emparejamientos con independencia aproximada a distancia [9]. Ninguno de estos resultados combina una muestra prescrita que se debe conservar, marginales exactas de salida y una pérdida cuantitativa en cada momento factorial respecto de esas marginales.

La compresión de la sección 4.2 sigue el argumento de Motzkin y Straus para formas cuadráticas en el símplex [12]. Las cotas de cola de la sección 7 siguen el método de momentos binomiales de Schmidt, Siegel y Srinivasan [21] y la versión de Chernoff de Panconesi y Srinivasan [17] para momentos de productos. La comparación prescinde de polinomios lorentzianos y de teoremas externos.

### 1.2. Organización

La sección 2 define las dos leyes y la sección 3 enuncia las cotas universales. Las secciones 4 y 5 prueban las cotas inferior y superior, respectivamente. La sección 6 trata dos bancos compartidos. La sección 7 aplica las cotas a un conjunto fijo de aristas, a etapas sucesivas y a cargas ponderadas. El apéndice B construye la entrada y calcula las probabilidades condicionales del banco.

## 2. Redes de bloques y las dos leyes marcadas

### 2.1. Redes y bancos

Una *red de bloques* tiene $s\ge1$ bloques. El bloque $i$ tiene un conjunto $D_i$ de tres filas distintas y otro $C_i$ de dos columnas privadas. Filas y columnas son disjuntas. Cada fila pertenece a $D_i$ para uno o dos bloques $i$, sus *solicitudes*. Una fila es *compartida* si tiene dos solicitudes y *privada* si tiene una. Las aristas físicas son

$$
E=\bigcup_{i=1}^s D_i\times C_i,\qquad |E|=6s.
$$

El grafo de bloques unidos por filas compartidas puede tener ciclos o varias componentes. Dos bloques pueden compartir dos o tres filas. La figura 1 muestra un bloque.

> **Figura 1.** Bloque $K_{3,2}$ con filas $D_i=\{v_1,v_2,v_3\}$ y columnas privadas $C_i=\{c_1,c_2\}$. Las aristas gruesas indican una de las seis inyecciones $C_i\to D_i$. Aquí se omite la fila $v_2$. La fila compartida $v_3$ solicita también un segundo bloque, parcialmente indicado con trazos discontinuos.

*(Fuente TikZ en `01_manuscript/figures/fig1es.tex`.)*

Sea $r$ el número de emparejamiento de $(\bigcup_iD_i\cup\bigcup_iC_i,E)$, el *rango físico*. Cada emparejamiento usa a lo sumo dos columnas por bloque, luego $r\le2s$.

El *banco* vive en un conjunto $V$ de $d+1$ vértices que contiene todos los vértices físicos, con $d$ impar y $d\ge5$, y es un emparejamiento perfecto uniforme $T$ de $V$. (Si hay un número impar $d$ de vértices genuinos, $V$ añade un vértice auxiliar y la restricción de $T$ a los vértices genuinos es un emparejamiento máximo uniforme. El vértice auxiliar solo interviene en la prueba y no cambia el banco.)

Una red tiene al menos $3s/2$ filas y exactamente $2s$ columnas, por lo que

$$
7s\le2d+2,\qquad j+2s\le d+1\quad(j\le r),\qquad\text{y}\quad s\ge48\Rightarrow d\ge167.\tag{2}
$$

En la segunda desigualdad, un emparejamiento de tamaño $j$ usa $j$ filas distintas además de las $2s$ columnas privadas.

### 2.2. La entrada prescrita

El apéndice B construye la ley conjunta de la entrada $(T,P)$. El banco $T$ es uniforme y el emparejamiento marcado $P\subseteq E$ tiene probabilidades de inclusión

$$
\mathbb P(S\subseteq P)=\frac{4^{-|S|}}{\prod_i(2)_{|S\cap E_i|}}\tag{3}
$$

para todo emparejamiento $S\subseteq E$, donde $E_i=D_i\times C_i$ y $(2)_k$ es el factorial descendente, $(2)_0=1$ y $(2)_1=(2)_2=2$. Un bloque que aporta una arista tiene factor $1/8$, uno que aporta dos tiene factor $1/32$ y los conjuntos incompatibles tienen probabilidad cero. Toda continuación debe evitar las aristas de $T\setminus P$, que llamamos *rechazos*.

Para generar solo las marcas bastan elecciones locales independientes. En cada bloque $i$ elíjase una inyección uniforme $U_i$ de $C_i$ en $D_i$ entre las seis posibles y ábrase una compuerta $G_i$ con probabilidad $3/4$. Cada fila $v$ elige una categoría al lanzar una moneda equilibrada. Una fila compartida elige entre sus bloques y una privada entre su bloque y el símbolo nulo. Consérvese la arista $vc$ de $U_i$ si la categoría de $v$ es $i$ y $G_i=1$. Denotamos el emparejamiento resultante por $N_0$.

La inyección $U_i$ contiene una arista dada con probabilidad $1/3$ y dos compatibles con probabilidad $1/6$. Cada categoría exigida aporta un factor $1/2$ y la compuerta aporta $3/4$ una vez por bloque ocupado. Recuperamos los factores $1/8$ y $1/32$ de (3), luego $\mathrm{Law}(N_0)=\mathrm{Law}(P)$.

Tras observar $P$, sorteamos $(U,\text{categorías},G)$ según su ley condicional dado $N_0=P$, sin consultar $T$. Al promediar sobre $P$ se recupera la ley conjunta de las variables auxiliares. Para una arista física $e$ del bloque $i$ con ambos extremos libres en $P$, la probabilidad condicional del banco es

$$
\mathbb P(e\in T\mid P)=\frac1d\Bigl(1+\frac{\mathbf 1_{\{|P\cap E_i|=1\}}}{d-2}\Bigr).\tag{4}
$$

El apéndice B prueba (4) y la cota condicional (B.3). Esta última es la única propiedad de la ley conjunta necesaria para (7).

### 2.3. Redirección

Abrimos todas las compuertas y partimos de $W=\{vc\in U_i: \text{la categoría de }v\text{ es }i\}$. Cada fila tiene un umbral uniforme común a todos los tiempos. Para $0\le h\le1$ definimos $V_h$ a partir de $W$. Si una fila compartida $v$ tiene categoría $i$, la inyección $U_i$ omite $v$ y la del otro bloque $i'$ solicitado por $v$ sí usa $v$, entonces $v$ se redirige a $i'$ cuando su umbral es a lo sumo $h$. Si una fila privada tiene categoría nula y su inyección la usa, se activa cuando el umbral es a lo sumo $h/3$.

Solo se redirigen filas ociosas y cada columna tiene una única fila en su inyección, por lo que $V_h$ es un emparejamiento y $W=V_0\subseteq V_h\subseteq V_{h'}$ para $h\le h'$. Toda arista física satisface

$$
\mathbb P(e\in V_h)=\frac{3+h}{18}.\tag{5}
$$

Para un emparejamiento $S\subseteq E$ sea $k_i=|S\cap E_i|$. Denotemos por $l_i$ el número de filas de $D_i$ que usan las aristas de $S$ en el otro bloque solicitado y por $n_0(S)$ el número de filas privadas usadas por $S$. Al condicionar en las inyecciones, la independencia de las categorías da la fórmula exacta

$$
\mathbb P(S\subseteq V_h)=2^{-|S|}\Bigl(1+\frac h3\Bigr)^{n_0(S)}\prod_i\frac{1+h l_i/(3-k_i)}{(3)_{k_i}}.\tag{6}
$$

La *ley de redirección* repara $V_h$ con las marcas originales. Definimos

$$
R_h=V_h\setminus(T\setminus P),\qquad 0\le h\le1.
$$

Así $R_h\cap T=P\cap T$ y $R_h$ es monótono en $h$. Escribamos

$$
L_d=1-\frac1d-\frac3{8d(d-2)}.
$$

**Proposición 2.1** (marginal exacta de redirección).
Para toda arista física $e$,

$$
p_R(h,d):=\mathbb P(e\in R_h)=\frac16-\frac1{24d}+\frac h{18}L_d .
$$
<!-- end -->

La prueba combina (4) con la probabilidad $3/8$ de que el bloque receptor contenga exactamente una arista de $P$ dada una propuesta de redirección y con la independencia condicional de las variables auxiliares y $T$ dado $P$.

### 2.4. Rescate

El rescate continúa desde $R_1$. Si una fila compartida tiene dos opciones en las inyecciones y el banco rechaza la elegida, la fila añade la otra cuando su variable uniforme es a lo sumo $\lambda$. La segunda opción no puede pertenecer a $T$, pues el banco ya empareja esa fila con la primera. Una fila privada de categoría nula usa el umbral

$$
r_\lambda=\frac13+\frac{\lambda}{6dL_d},\qquad 0\le\lambda\le1,
$$

y su nueva arista privada solo se acepta si no pertenece a $T\setminus P$. Las variables uniformes se conservan en toda la trayectoria. La uniforme privada decide la activación con umbral $1/3$ en $R_1$. Llamemos $Q_\lambda$ a la salida (la *ley de rescate*). Entonces

$$
P\subseteq R_1=Q_0\subseteq Q_u\subseteq Q_v,\qquad Q_\lambda\cap T=P\cap T\qquad(0\le u\le v\le1).
$$

**Proposición 2.2** (marginal exacta de rescate).
Para toda arista física $e$,

$$
p_Q(\lambda,d):=\mathbb P(e\in Q_\lambda)=\frac29-\frac{7-2\lambda}{72d}-\frac1{48d(d-2)}=p_R(1,d)+\frac{\lambda}{36d}.
$$
<!-- end -->

Para $\lambda=1$ la marginal es $2/9-5/(72d)-1/(48d(d-2))$. Si alguna fila es compartida, esta es la mayor marginal uniforme de una continuación que conserva la muestra y respeta los rechazos dentro de las inyecciones fijas. La formalización prueba este techo junto con la reserva $1/(91s)$ (apéndice A).

### 2.5. Momentos factoriales y reservas

Para una ley $X$ sobre emparejamientos de $E$ y $w\in\mathbb R_{\ge0}^E$ definimos

$$
J^X_j(w)=[z^j] \mathbb E\prod_{e\in X}(1+zw_e),\qquad \Lambda_X(w)=\sum_{e\in E}\mathbb P(e\in X) w_e .
$$

Ambas leyes tienen marginales uniformes, luego $\Lambda_X(w)=p_X\sum_ew_e$ con $p_X$ igual a la marginal de la proposición 2.1 o 2.2 en el tiempo efectivo. Siempre $J_0^X=1$, $J_1^X=\Lambda_X$ y $J_j^X\equiv0$ para $j>r$.

**Definición 2.3**.
Sean $\gamma\ge0$ y $n\in\mathbb N$. Una ley $X$ tiene *reserva $\gamma$ hasta el rango $n$* si

$$
j! J^X_j(w)\le\Lambda_X(w)^j C_j(\gamma)\qquad(w\ge0, 0\le j\le n),
$$

y $J^X_j\equiv0$ para $j>n$. Una constante $g$ es una *constante de reserva común* si para toda red admisible con $s$ bloques, todo $d\ge5$ impar y todo $h,\lambda\in[0,1]$, tanto $R_h$ como $Q_\lambda$ tienen reserva $g/s$ hasta el rango $2s$. Sea $g^\ast$ el supremo de las constantes comunes. <!-- end -->

Si $\gamma\le1/(2n)$, cada factor de $C_j(\gamma)$ con $j\le n$ es positivo y $C_j$ decrece en $\gamma$. Una reserva $\gamma$ implica entonces toda reserva menor. En particular, las constantes comunes forman un intervalo que contiene $0$.

## 3. Resultados principales

**Teorema 3.1** (reserva universal).
Sea $\bar g=18351/200000$. Consideremos una red de $s\ge1$ bloques, un banco de $d+1$ vértices que contenga los vértices físicos, con $d$ impar y $d\ge5$, y la entrada prescrita $(T,P)$. Para todo $h\in[0,1]$ y toda $\lambda\in[0,1]$, las leyes $R_h$ y $Q_\lambda$ tienen reserva $\bar g/s$ hasta el rango $2s$. En concreto,

$$
j! J^{X}_j(w)\le\bigl(p_X\textstyle\sum_ew_e\bigr)^j\displaystyle\prod_{a=0}^{j-1}\Bigl(1-\frac{a\bar g}{s}\Bigr)\qquad(X\in\{R_h,Q_\lambda\}, w\ge0, 0\le j\le2s),
$$

donde $p_X$ es la marginal exacta de $X$, y $J^X_j\equiv0$ para $j>2s$. En grados $0$ y $1$ hay igualdad. <!-- end -->

**Teorema 3.2** (constante común óptima).
La constante de reserva común óptima satisface

$$
\frac{18351}{200000}\le g^\ast\le\frac{58}{553}.
$$
<!-- end -->

La cota inferior es el teorema 3.1. La superior solo usa la redirección en $h=1$ sobre una red fija de ocho bloques. El dato de grado dos es el siguiente resultado exacto para la ley sin reparar.

**Proposición 3.3** (reserva de grado dos de $V_h$).
Para toda red de $s\ge1$ bloques, todo $h\in[0,1]$ y toda $w\ge0$,

$$
2J_2^{V_h}(w)\le\Bigl(1-\frac{58}{553 s}\Bigr)\Bigl(\frac{3+h}{18}\sum_ew_e\Bigr)^2 .
$$

Hay igualdad para la red y la carga de la sección 5 en $h=1$. Por tanto $\gamma_2(V)=58/(553s)$ es la mayor reserva de grado dos de $V_h$ uniforme en redes y tiempos. <!-- end -->

**Observación 3.4** (alcance).
Los teoremas 3.1 y 3.2 se refieren a las dos leyes prescritas con sus marginales exactas, en las redes indicadas y bajo las inyecciones canónicas. Quedan fuera otras leyes de $P$, las continuaciones que cambian las inyecciones y los emparejamientos de grafos generales. El valor de $g^\ast$ sigue abierto (sección 9). <!-- end -->

## 4. Demostración de la reserva universal

Reducimos la actividad a un emparejamiento. El costo de pasar de las leyes marcadas a un arreglo auxiliar depende del tamaño del banco y del grado. Para compensarlo necesitamos un ahorro en el momento auxiliar. El lema 4.1 lo expresa como producto. Para $s\ge48$ estimamos su logaritmo y para $s<48$ usamos directamente los factores.

### 4.1. Marginales exactas y grados extremos

Podemos sortear las variables auxiliares por adelantado como en la sección 2.2 o, tras observar $P$, usar su ley posterior dado $N_0=P$. En ambas familias y en todo tiempo, las construcciones tienen las mismas probabilidades de inclusión. Se siguen las proposiciones 2.1 y 2.2, las igualdades en grados $0$ y $1$ y la anulación de los coeficientes por encima del rango físico. Si $\Lambda_X(w)=0$, todos los grados positivos se anulan.

### 4.2. Reducción a soportes compatibles y comparación con un arreglo auxiliar

Fijemos $j\ge2$. Si dos aristas activas comparten un extremo, ningún monomio de inclusión contiene ambas. Al fijar la suma de sus actividades, $J_j$ es afín en la primera. Podemos pasar toda la suma a una de ellas sin disminuir $J_j$. La uniformidad de las marginales preserva $\Lambda_X$. Al repetir el paso queda un emparejamiento. Llamamos *compatible* a tal soporte. Su elección puede depender de $j$.

Comparamos las leyes marcadas con la redirección sin reparar en un tiempo auxiliar. Para $j\ge2$ definimos

$$
a=\Bigl(d+\frac{2(j-1)}{d-3}\Bigr)^{-1},\quad q=1-a,\quad g_1=\frac{3+q}4,\quad c=\frac q{dL_d},\quad m_V(u)=\frac{3+u}{18}.
$$

Para el rescate sean $\alpha_\lambda=g_1+\lambda c/4$, $u_\lambda=(q-\lambda c/4)/\alpha_\lambda$ y $H_\lambda^2=1+3(a^2+\lambda^2c^2)/(16\alpha_\lambda^2)$. La comparación de probabilidades de inclusión da

$$
J_j^{Q_\lambda}(w)\le K_j^\ast(\lambda) (H_\lambda\alpha_\lambda)^j J_j^{V_{u_\lambda}}(w),\tag{7}
$$

donde, para $j=2n+\epsilon$ con $\epsilon\in\{0,1\}$,

$$
K_j^\ast(\lambda)=\sum_{k=0}^j[t^k]W_j(t)\,\rho_k,\qquad W_j(t)=\bigl[1-\beta+\beta(1-\theta+\theta t)^2\bigr]^n\bigl[1-\beta\theta+\beta\theta t\bigr]^\epsilon,
$$

con $\theta=\lambda/(dq+\lambda)$, $\beta=1/(1+3(1-\theta)^2)$ y $\rho_k=d^k\prod_{u=0}^{k-1}(d-2u)^{-1}$. Aquí $\prod_{u=0}^{k-1}(d-2u)^{-1}$ es la probabilidad de que $k$ pares fijos disjuntos de $V$ pertenezcan al banco uniforme.

*Demostración de (7).* Fijemos un emparejamiento de tamaño $j$ e inyecciones que lo realicen. Para una arista del bloque $i$ sea $f_i=q+aG_i$. El lema B.5 acota un término con $k$ disparadores y $b$ requisitos ordinarios por $d^{-k}q^b\rho_k$. Omitamos primero $\rho_k$. Al promediar categorías y relojes, cada fila aporta $1/2$ veces uno de estos factores según sea privada, compartida omitida por la otra inyección o compartida usada por la otra inyección en el bloque $i'$.

$$
f_i+qr_\lambda,\qquad f_i+q,\qquad f_i+(\lambda/d)(1-G_{i'}).
$$

La categoría propia aporta uno para una arista retenida y $q$ en otro caso. En el último caso la categoría opuesta exige un disparador. Los pesos de la expansión reponderan la ley de las compuertas por el producto de los factores de fila. Cerrar una compuerta solo puede reducir sus contribuciones propias y aumenta a lo sumo dos factores opuestos, cada uno en una razón a lo sumo $1+\lambda/(dq)=(1-\theta)^{-1}$. La razón inicial entre cierre y apertura es $1/3$. Aun dadas las demás compuertas, la probabilidad de cierre es a lo sumo $\beta$.

Revelemos las compuertas en orden con uniformes independientes. La cota condicional persiste al promediar sobre las ocultas, de modo que variables de Bernoulli independientes de parámetro $\beta$ dominan los indicadores de cierre. Dadas las compuertas, los disparadores son independientes, con probabilidad a lo sumo $\theta$ en un origen cerrado y cero en otro caso. Con otra uniforme por fila y grupos unitarios para las plazas sobrantes obtenemos grupos independientes $C\cdot\mathrm{Bin}(m,\theta)$ con $C\sim\mathrm{Bernoulli}(\beta)$, $m\le2$ y tamaño total $j$.

Como $\rho_k$ crece con $k$, bastan estos grupos. Para ver por qué los pares dan la cota superior, fijemos el total $r$ de los otros grupos y tomemos dos grupos unitarios. Sustituir sus compuertas independientes por una común conserva cada probabilidad de éxito en $\beta\theta$ y eleva la de dos éxitos de $\beta^2\theta^2$ a $\beta\theta^2$. El cambio en la media condicional de $\rho$ es
$$
\beta(1-\beta)\theta^2\bigl(\rho_{r+2}-2\rho_{r+1}+\rho_r\bigr)\ge0,
$$
por convexidad discreta. Al emparejar los grupos unitarios hasta dejar a lo sumo uno obtenemos el polinomio generador $W_j$.

Así se restituye $\rho_k$ con costo a lo sumo $K_j^\ast$. En la esperanza restante con la ley original aumentamos $\lambda/d$ a $\lambda c$ pues $q\ge L_d$. Cada compuerta aparece en dos factores de fila a lo sumo, uno por arista de la inyección. La esperanza del producto se acota por el producto de las normas de segundo momento. En efecto, integramos cada compuerta aplicando Cauchy–Schwarz a sus dos factores y completando con la constante uno si hace falta. Al repetir se integran los cuadrados de los factores originales sobre todas sus compuertas.

Las tres medias son $\alpha_\lambda(1+u_\lambda/3)$, $\alpha_\lambda(1+u_\lambda)$ y $\alpha_\lambda$. Por independencia, cada varianza es a lo sumo $3(a^2+\lambda^2 c^2)/16$. Cada norma es entonces a lo sumo $H_\lambda$ veces su media. Al extraer $\alpha_\lambda$ por fila quedan exactamente los factores de categoría de $V_{u_\lambda}$. Promediar las inyecciones da (6), pues cada bloque omite una fila disponible uniforme. Multiplicar por los monomios de actividad y sumar prueba (7). ∎

Se requiere $j\le(d+1)/2$, que se sigue de (2). Para $\lambda=0$ tenemos $\theta=0$ y $K_j^\ast(0)=1$. Al dividir por $\Lambda_{Q_\lambda}^j$, el precio exacto de la transferencia es

$$
K_j^\ast(\lambda)\Bigl(\frac{H_\lambda b_\lambda}{p_Q(\lambda,d)}\Bigr)^j,\qquad b_\lambda=\alpha_\lambda m_V(u_\lambda)=\frac29-\frac{7a}{72}+\frac{\lambda c}{36}.
$$

El numerador contiene la intensidad del comparador y el denominador la marginal exacta de salida. La identidad

$$
q p_R(1,d)-L_d b_0=\frac{1/d-a}8+\frac{3+q}{64d(d-2)}>0
$$

muestra, al comparar los coeficientes $c/36$ y $1/(36d)$ de $\lambda$, que $b_\lambda/p_Q(\lambda,d)$ crece en $\lambda$, y $K_j^\ast$ también crece. La parte variable de $H_\lambda^2$ alcanza su máximo en un extremo, y en $[0,1]$ lo alcanza en $\lambda=1$. Para la redirección sean $g_2=(3+q^2)/4$ y $\eta=q/g_1$. Entonces

$$
J_j^{R_h}(w)\le g_2^{j/2}J_j^{V_{\eta h}}(w),
$$

con precio normalizado $(\sqrt{g_2} m_V(\eta h)/p_R(h,d))^j$, creciente en $h$. En $h=1$ coincide con el precio de rescate en $\lambda=0$, pues $g_1^2H_0^2=g_2$, $u_0=\eta$, $p_Q(0,d)=p_R(1,d)$ y $K_j^\ast(0)=1$. En los rayos de bancos grandes el costo de rescate en tiempo uno acota ambos costos.

Para $s\ge48$ usamos la siguiente cota del costo del banco en función del grado.

$$
K_j^\ast(1)\Bigl(\frac{H_1b_1}{p_Q(1,d)}\Bigr)^j\le(1-A'_d)^{-j},\qquad A'_d=\frac{197}{528d^2}+\frac{(115/72)(j-1)+10/9}{d^3}.\tag{8}
$$

*Demostración de (8).* Damos las estimaciones para $d\ge167$, todo el rango necesario aquí. Sea $\Delta$ la diferencia hacia adelante y $N$ una variable con polinomio generador $W_j$ en $\lambda=1$. Todas las diferencias de $\rho$ con índices a lo sumo $j$ son no negativas. Para cualquier sucesión $f$, la regla del producto da $\Delta^n(rf_r)=(r+n)\Delta^n f_r+n\Delta^{n-1}f_r$. La aplicamos a ambos lados de $(d-2r)\Delta\rho_r=2r\rho_r$. Al trasladar el término $-2n\Delta^n\rho_r$ al lado derecho resulta
$$
(d-2r-2n)\Delta^{n+1}\rho_r=2(r+2n)\Delta^n\rho_r+2n\Delta^{n-1}\rho_r
$$
para $n\ge1$ y $r+n+1\le j$. En particular $\Delta\rho_0=0$. Sean $m=j-2$, $B=\beta^2\binom j2+\beta(1-\beta)j/2$. A lo sumo $j/2$ pares de plazas comparten compuerta. Al sumar sobre pares distinguidos de éxitos y acotar cada éxito adicional por $\theta$ obtenemos
$$
\mathbb E\binom N{k+2}\le B\theta^2\binom mk\theta^k\quad(0\le k\le m).
$$
Cada subconjunto de éxitos se cuenta al menos una vez. Como $\theta\le1/d$, el desarrollo de Newton da, para $R\sim\mathrm{Bin}(m,1/d)$,
$$
K_j^\ast(1)=\mathbb E\rho_N\le1+B d^{-2}\mathbb E\Delta^2\rho_R .
$$

Para $r=2,3$ y $0\le h\le j-r$, la esperanza de $\rho_{r+\mathrm{Bin}(h,1/d)}$ es a lo sumo $2\rho_r$. Tras dividir por $\rho_r$, el término $k\ge1$ de la suma binomial es a lo sumo
$$
\frac1{k!}\prod_{v=0}^{k-1}\frac{h-v}{d-2r-2v}\le\frac{0.51}{k!}.
$$
En efecto $2h\le d-2r+1$, por lo que la primera razón es a lo sumo $0.51$ y las demás a lo sumo uno. Sumamos usando $1+0.51(e-1)<2$. Ahora $d\Delta^2\rho_r=2\rho_{r+2}+2r\Delta\rho_{r+1}$. En la esperanza del segundo término distinguimos un éxito binomial y usamos $\Delta\rho_{r+1}\le\rho_{r+2}$. Resulta
$$
d\mathbb E\Delta^2\rho_R\le4\rho_2+(4m/d)\rho_3\le4\rho_2+2\rho_3<7,
$$
sin el segundo término si $m=0$. Como $\beta\le0.29$, tenemos $7B\le j((j-1)/3+5/6)$.

Finalmente $H_1\le1+1/(4d^2)$ por $a\le1/d$, $c\le1/(d-2)$ y $\alpha_1\ge1-1/(4d)$. Escribamos $p=p_Q(1,d)\ge1/5$. Por resta directa,
$$
b_1-p=\frac7{72}(1/d-a)+\frac{c-1/d}{36}+\frac1{48d(d-2)}.
$$
Aquí $1/d-a\le13(j-1)/(5d^3)$ y $c-1/d=(1/d-a+3/(8d(d-2)))/(dL_d)\le2/d^3$ por $2j\le d+1$. Así,
$$
\frac{b_1}{p}-1\le\frac{65}{528d^2}+\frac{91(j-1)/72+5/18}{d^3}.
$$
Al sumar las tres cotas logarítmicas mediante $\log y\le y-1$ obtenemos a lo sumo $jA'_d$. Como $0<A'_d<1$, al exponenciar se sigue (8). ∎

### 4.3. Producto de contracción con precios certificados

Fijemos un soporte compatible $S$, es decir, aristas activas sin extremos comunes, y un tiempo auxiliar $u\in[0,1]$. El *arreglo auxiliar* es $q_W=\mathbb P(W\subseteq V_u)$ para $W\subseteq S$. Las entradas unitarias valen $m_V(u)$ y las normalizadas $q_W/m_V(u)^{|W|}$ se factorizan por bloques en factores locales que solo dependen de los números de filas seleccionadas salientes y entrantes de cada bloque. Una arista de $S$ sale del bloque que contiene su columna. Si la fila es compartida, la arista entra en el otro bloque solicitado.

Usamos $q$ (el *arreglo original*) o un mayorante coeficiente a coeficiente $q^+\ge q$ con las mismas entradas vacía y unitarias (el *arreglo topológico*). Sea $x=u/(3+u)$. Cuando $W$ usa una salida y una entrada de un bloque, su factor original es $1+x/2$. Llamamos *exceso* a la diferencia entre este factor y uno, es decir, $x/2=u/(2(3+u))$. Alcanza $1/8$ en $u=1$. Si el soporte completo $S$ tiene dos salidas y una entrada en ese bloque, el arreglo topológico sustituye este factor por $1+\mu_m x$, donde $m$ cuenta las salidas compartidas del bloque y $(\mu_0,\mu_1,\mu_2)=(1/2,66/125,131/250)$. Los demás factores no cambian. Como $q$ y $q^+$ tienen la misma intensidad, una cota de los coeficientes normalizados de $q^+$ vale para $q$.

Sea $q$ un arreglo estrictamente positivo sobre los subconjuntos de $S$ con $q_\emptyset=1$. Para un conjunto $A\subseteq S$ de $a$ aristas *fijadas*, el arreglo condicional es $W\mapsto q_{A\cup W}/q_A$ en $W\subseteq S\setminus A$, con entradas unitarias $p^A_e=q_{A+e}/q_A$. El *coeficiente normalizado de orden $m$* en $A$ es

$$
L(A,m)=\max\Bigl\{m!\sum_{|W|=m}\frac{q_{A\cup W}}{q_A}\prod_{e\in W}b_e:\ b\ge0,\ \sum_{e\notin A}p^A_eb_e=1\Bigr\},
$$

y la *matriz de déficit normalizado* de las aristas restantes es

$$
M_A=\mathbf 1\mathbf 1^{\mathsf T}-R^A,\qquad R^A_{ef}=\frac{q_{A+e+f}\,q_A}{q_{A+e}\,q_{A+f}}\ (e\ne f),\qquad R^A_{ee}=0,
$$

indexada por $S\setminus A$ y usada en coordenadas $x_e=p^A_eb_e$. Para $A=\emptyset$ y el arreglo original es la matriz de déficit de la sección 5. Un número $K>0$ es una *capacidad* en $A$ si $\mathbf x^{\mathsf T}M_A\mathbf x\ge(\sum_ex_e)^2/K$ para todo $\mathbf x\ge0$.

El rango físico $r$ acota el grado del polinomio en toda la red. El producto siguiente usa el tamaño del soporte concreto $S$. Tenemos $|S|\le r\le2s$ y los coeficientes sobre $S$ se anulan por encima de $|S|$.

**Lema 4.1** (producto de contracción). Sea $S$ un soporte compatible, $q$ un arreglo estrictamente positivo sobre los subconjuntos de $S$ con $q_\emptyset=1$, y $2\le j\le|S|$. Supongamos que para cada profundidad $0\le a\le j-2$ existe $K_a\ge1$ que es capacidad en todo $A\subseteq S$ con $|A|=a$. Entonces

$$
L(\emptyset,j)\le\Pi_j=\prod_{a=0}^{j-2}\Bigl(1-\frac1{K_a}\Bigr)^{j-1-a}.
$$

Si además $\mathbf x^{\mathsf T}M_\emptyset\mathbf x\ge\eta$ para todo $\mathbf x\ge0$ con $\sum_ex_e=1$, donde $\eta>1/K_0$, se puede multiplicar $\Pi_j$ por $\min\{1,(1-\eta)/(1-1/K_0)\}^{j-1}$. <!-- end -->

*Demostración.* Sea $F_{A,m}(b)$ el polinomio que se maximiza al definir $L(A,m)$. El símplex normalizado es compacto porque todos los $p_e^A$ son positivos. Elijamos un maximizador $b$ y pongamos $x_e=p_e^A b_e$. Para cada arista activa $e$ (con $x_e>0$), la dirección $b-\mathbf e_e/p_e^A$ es factible para pasos pequeños de ambos signos, donde $\mathbf e_e$ es el vector coordenado. La derivada direccional se anula. La identidad de Euler y la derivación de los monomios sin cuadrados dan
$$
mL(A,m)=\frac{\partial_eF_{A,m}(b)}{p_e^A}
       =mF_{A+e,m-1}(b).
$$
El polinomio hijo usa la restricción de $b$ a las aristas restantes. Su intensidad es $t_e=\sum_{f\ne e}R^A_{ef}x_f$. Como $\sum_e x_e=1$, la cota de capacidad da
$$
\sum_e x_et_e=1-\mathbf x^{\mathsf T}M_A\mathbf x\le1-1/K_a.
$$
Alguna arista activa satisface entonces $t_e\le1-1/K_a$. Si cada máximo hijo es a lo sumo $D_{a+1,m-1}$, la homogeneidad en esta arista da $L(A,m)\le D_{a+1,m-1}(1-1/K_a)^{m-1}$. Cuando $t_e=0$ el polinomio hijo se anula para $m\ge2$. Iterando hasta $m=1$, donde $L=1$, obtenemos $\Pi_j$. La cota reforzada en la raíz sustituye $1-1/K_0$ por $1-\eta$ en el primer paso. Aplicado a $q^+$, el lema acota $j!J_j/\Lambda^j$ para la ley auxiliar. ∎

Dos bloques forman un *par recíproco completo* si cada uno tiene dos salidas y una entrada en $S$ y dos filas compartidas distintas dan una arista en cada sentido entre ellos. Los bloques $0$ y $1$ de la figura 2 dan un ejemplo. La única entrada de cada bloque determina su pareja.

Las capacidades provienen de precios certificados. Un *precio* es un vector racional que asigna un presupuesto a cada bloque según sus rasgos locales. Estos incluyen el bloque, las aristas fijadas salientes y entrantes, el flujo en sus puertos, las salidas libres, la pertenencia a un par recíproco completo, el indicador de dos salidas compartidas y el número de aristas privadas fijadas. Al sumar los presupuestos resulta una *recta de capacidad* afín

$$
K_\pi(A)=A_0s+A_1a+A_QY+A_2B-w\Delta-\tau p,\qquad w,\tau\ge0,
$$

donde $a=|A|$, $B$, $Y$ y $\Delta$ son los invariantes del soporte definidos abajo y $p$ cuenta las aristas privadas fijadas.

Asignamos a los receptores de aristas compartidas dos potenciales no negativos, afines por tramos con nodos racionales. Cada arista compartida suma un potencial en destino y lo resta en origen. Los potenciales se cancelan al sumar sobre bloques. En cada configuración local el aporte del bloque a $K+\mathbf x^{\mathsf T}M_A\mathbf x-2\|\mathbf x\|_1$ es una forma cuadrática. Verificamos su definición positiva mediante menores principales iniciales exactos y acotamos el mínimo completando cuadrados en los nodos y en la semirrecta final. Al sumar resulta $K+\mathbf x^{\mathsf T}M_A\mathbf x-2\|\mathbf x\|_1\ge0$ para $\mathbf x\ge0$ y al reescalar $\mathbf x$ obtenemos $\mathbf x^{\mathsf T}M_A\mathbf x\ge\|\mathbf x\|_1^2/K$.

Omitir $-w\Delta$ y $-\tau p$ da las capacidades más simples $A_0s+A_1a+A_2B$ y $A_0s+A_1a+A_QY+A_2B$. Conservar $-w\Delta$ da el *precio de rango* y conservar $-\tau p$ da el *crédito privado*. El crédito descuenta $\tau\in\{4,6,8,10,12,16\}$ por arista privada fijada. Solo se gasta a poca profundidad, según un programa fijado por registro antes de condicionar y solo en tiempos $u\ge49/50$, donde vale la reserva privada.

Un *precio de ventana* solo se aplica en $[0,\bar u]$ con $\bar u\in\{19/20,97/100,49/50\}$. Sus comprobaciones locales usan los coeficientes de exceso en $x=\bar u/(3+\bar u)$. Como $1-1/K$ crece con $K$, cada recta de capacidad da un valor admisible de $K_a$ en el lema 4.1. Tomamos para $K_a$ el mínimo de una familia finita de rectas del mismo arreglo. Mantenemos separados ambos arreglos hasta después de la contracción.

Describimos el soporte por sus densidades $(B/s,Y/s,\Delta/s)$, donde $B$ cuenta los bloques con dos salidas compartidas, $Y$ los pares recíprocos completos y $\Delta=2s-|S|$ es la pérdida de rango del soporte. Cada arista compartida elegida usa dos incidencias de fila, luego $4B\le3s$. Los pares recíprocos son disjuntos, por lo que $Y\le s/2$. El recuento de incidencias da $|S|\le\min\{2s,3s-2B,3s-B-2Y\}$. El atlas cubre así la caja $[0,3/4]\times[0,1/2]\times[0,2]$.

El tiempo auxiliar $u$ puede depender del grado. Dividimos su rango en $u=49/50$. En la *ventana fría* $u\le49/50$ ya bastan los precios de ventana para obtener la reserva. El atlas de la sección 4.5 trata el rango $49/50\le u\le1$, la *ventana cálida*. Las leyes son las mismas en ambas ventanas.

### 4.4. La desigualdad escalar

Escribamos $x=1/s$ y $t=(j-1)/s$. Sea $U_j$ la cota del momento auxiliar normalizado del lema 4.1 con las capacidades de la sección 4.3. Por (8), el teorema 3.1 para $s\ge48$ se sigue de

$$
x\bigl(\log C_j(\bar g/s)-\log U_j\bigr)\ge x j [-\log(1-A'_d)]\tag{9}
$$

siempre que $U_j>0$. Si se anula el momento auxiliar, la comparación es inmediata. Con $S_0=48$, $q_0=(7S_0-2)/(2S_0)$, $u_0=197/(528q_0^2)+10/(9S_0q_0^3)$ y $u_1=115/(72q_0^3)$, (2) da $A'_d\le x^2(u_0+u_1t)$ y el lado derecho de (9) es a lo sumo $c_0x^2(t+x)(u_0+u_1t)$ con $c_0=[1-(u_0+2u_1)/S_0^2]^{-1}$.

Comparamos la suma sobre profundidades de la izquierda con su integral triangular mediante una regla exacta de cuadratura. Para un salto de altura $J_v$ en profundidad $v$ la suma discreta difiere de la integral a lo sumo en $x|J_v|(t-v)_+/2$, y el costo total es lineal en las alturas.

Los registros que transportan un perfil anterior a la nueva constante restan un mayorante del costo adicional

$$
\frac{g}{1-gu}-\frac{g_0}{1-g_0u}=\frac{g-g_0}{(1-g_0u)(1-gu)}
$$

de un minorante ya certificado, mediante una constante o una cuerda afín. Al aumentar el corte de rango, la ganancia $1/K'-1/K=(K-K')/(KK')\ge(K-K')/M^2$ paga el paso entre cortes.

### 4.5. Atlas racional para $s\ge48$

Las secciones 4.5 y 4.6 describen la cobertura verificada en Lean. La sección 8 da los recuentos del cálculo racional separado.

Un *registro* especifica una caja de densidades y rangos, las rectas de capacidad, sus cortes y un perfil. Afirma (9) en toda la caja para $0\le x\le1/48$. Puede usar un perfil ya certificado en $g_0$ y restar el mayorante constante o afín de la sección 4.4. Fijamos todos los cortes y créditos privados antes de condicionar. Solo afectan a la cota.

La prueba en Lean cubre la ventana cálida $49/50\le u\le1$ con $866$ cajas. Hay $520$ registros ordinarios, incluidos $20$ con crédito privado, $254$ adaptativos y $92$ con certificados en vértices. Este último grupo usa $592$ perfiles, de los que $72$ contienen en total $1204$ saltos de precio. Las $1698$ hojas del árbol de cobertura remiten a los $866$ registros. Algunos cubren varias hojas.

Para comprobar una caja comparamos primero el perfil con una cota tangente cóncava en los dos extremos de cada celda en $z=a/s$, donde la recta de capacidad es afín. En $x=1/s$ la holgura tiene forma $I+Lx+Dx^2-Vx^3$ con $L,V\ge0$, de modo que basta comprobar la no negatividad en $0$ y $m$ en cada intervalo $[0,m]$. Usamos coeficientes de Bernstein en $t$, bisecando cuando es necesario. Para las densidades tomamos la peor ordenada en la caja o combinamos certificados en sus vértices. El núcleo de Lean evalúa estas pruebas racionales.

*Ejemplo* (un registro del atlas cálido). Consideremos la caja $B/s\in[9/16,3/4]$, $Y/s\in[0,1/2]$, $\Delta/s\in[0,2]$, con $s\ge48$, $u\in[49/50,1]$, objetivo $\bar g$ y sin crédito privado. Su perfil es $\varphi(t)=A+L_0t+\sum_{i=1}^{22}c_i(t-b_i)_+$ con $A=55081611/5000000000$, $L_0=-6795061/50000000$ y $22$ términos de parte positiva con $c_i>0$ y $b_i\in[1/25,1]$. El eje de profundidad $z\in[0,2]$ se divide en $32$ celdas, cada una con recta de capacidad $k(z)=\alpha+\beta z$ y punto de tangencia $r$.

En la primera celda, $0\le z\le1/25$, usamos un precio de la sección 4.3 con $A_Q=w=\tau=0$ y
$$
(A_0,A_1,A_2)=\left(\frac{5369823}{400000},\frac{25377291}{2000000},-\frac{3289343}{500000}\right).
$$
Como $A_2<0$, la ordenada $A_0+A_2 B/s$ es máxima en $B/s=9/16$. La cota de capacidad en la celda es
$$
k(z)=\frac{K_a}{s}=\frac{77792373}{8000000}+\frac{25377291}{2000000}z.
$$
Con $r=9977819/1000000$ y $T(z)=2/r-k(z)/r^2-\bar g/(1-\bar gz)$, el núcleo comprueba $\varphi(0)\le T(0)$ y $\varphi(1/25)\le T(1/25)$ con holguras de aproximadamente $5\cdot10^{-11}$. Como $T$ es cóncava y queda por debajo de $1/k(z)-\bar g/(1-\bar gz)$, obtenemos $\varphi(z)\le1/k(z)-\bar g/(1-\bar gz)$ en la celda.

En cada uno de los $23$ tramos del eje $t$, la holgura

$$
G(x,t)=I(t)+xt\Bigl(\frac A2-\frac{t}{4000}\Bigr)+x^2\Bigl(\frac{A-\varphi(t)}6-\frac{t}{4000}\Bigr)-c_0x^2(t+x)(u_0+u_1t),
$$

donde $I(t)=\int_0^t(t-v)\varphi(v)\,dv$ y los términos en $t/4000$ provienen del error de cuadratura $1/2000$ de la sección 4.4, debe ser no negativa para $0\le x\le\min(t,1/48)$. En el primer tramo, $t\in[0,1/25]$, el núcleo comprueba $G(0,t)\ge0$, $G(t,t)\ge0$ en $[0,1/48]$ y $G(1/48,t)\ge0$ en $[1/48,1/25]$. El principio de extremos para cúbicas cubre entonces todo $x$. El punto $x=0$ no es físico pero se conserva como extremo izquierdo. Allí $G(0,t)=I(t)$, que se anula a segundo orden en $t=0$ y se acepta con coeficientes de Bernstein no negativos.

### 4.6. El puente finito para $s<48$ y el par $(2,7)$

Para $1\le s<48$ la prueba usa la constante mayor $g_f=1147/12500=0.09176$. Sean $B$ e $Y$ como antes y sea $r_{\max}=\min\{2s, 3s-2B, 3s-B-2Y\}$ el máximo tamaño de soporte posible. Para cada $j\le r_{\max}$ admisible y cada profundidad $a$, cada precio de la familia elegida da una capacidad y el mínimo de la familia da $K_a$.

Usamos tres comparadores, cada uno con su familia de cotas afines y su cota inicial $\eta$. El primero usa cinco rectas $A_0s+A_1a$ para el arreglo original. El segundo usa rectas conjuntas $A_0s+A_1a+A_QY+A_2B-w\Delta$ para el topológico, válidas en todo tiempo, con $\Delta$ evaluada en $|S|=r_{\max}$. El tercero usa rectas $A_0s+A_1a$ para el topológico certificadas en las ventanas frías $u\le19/20$, $97/100$, $49/50$, solo cuando el tiempo auxiliar pertenece a la ventana.

Para ambos arreglos podemos usar $\eta=1/(Ds)$ con el menor parámetro de ventana admisible $D$. La cota cuadrática de la sección 5 permite $D=553/58$ cuando el exceso de cada factor de una salida y una entrada es a lo sumo $1/8$. Basta que $x\le1/4$ para el arreglo original y que $x\le125/528$ para el topológico, pues $(66/125)(125/528)=1/8$. En estas dos ventanas la tabla de Lean usa el valor conservador $D=(1001/1000)(553/58)$. Para $s=1$ se usa el valor exacto $1/4$. La contracción da para cada comparador el producto

$$
\min\bigl(1-1/K_0, 1-\eta\bigr)^{j-1}\prod_{a=1}^{j-2}\bigl(1-1/K_a\bigr)^{j-1-a},
$$

que dividimos por $C_j(g_f/s)$ y elevamos al cuadrado. Maximizamos sobre los estados admitidos por cada comparador y luego tomamos el mínimo entre comparadores.

Para $(s,j)$ fijo, un *rayo* cubre todos los bancos de parámetro impar desde cierto extremo en adelante. Para $d\ge13$ los cargos del banco tienen forma $b/d^2+c/d^3$ con coeficientes positivos y el factor decrece más allá del extremo certificado. Para bancos menores usamos el polinomio exacto del factor con compuertas. En un intervalo de rescate evaluamos el banco y la intensidad en el extremo derecho, la norma en el extremo que da el mayor valor y el tiempo auxiliar en el izquierdo.

La prueba en Lean trata un bloque por separado y usa $2208$ rayos para $2\le s\le47$. Su lista finita tiene $89$ filas con $s\le10$ que cubren $897$ intervalos de tiempo en total, y su tabla de cotas iniciales tiene $18$ filas.

*Por qué dos bloques requieren otro argumento.* Sean $s=2$, $d=7$ y $j=2$. En un soporte de cuatro aristas, el producto del costo de transferencia y la cota auxiliar debe ser a lo sumo $C_2(g_f/2)=0.95412$. En $\lambda=0.664$ basta la cota $U=0.933995$ para este soporte. En $\lambda=0.665$ y en $\lambda=1$ ninguna cota auxiliar válida da el producto exigido. La obstrucción proviene de la comparación, por lo que estimamos directamente la ley marcada.

Para cada ley promediamos las cotas de fila sobre inyecciones, categorías y compuertas en cada soporte compatible de tamaño a lo sumo cuatro. Escribamos $a_j$ y $q_j=1-a_j$ para el riesgo $a$ y la probabilidad de supervivencia $q$ de la sección 4.2 en grado $j$. Para rescate usamos además $c_j=\min\{1/(d-2j+2),3/d\}$. Para $j=2,3,4$ las ternas $(q_j,a_j,c_j)$ son $(13/15,2/15,1/5)$, $(7/8,1/8,1/3)$ y $(15/17,2/17,3/7)$. Las desigualdades polinómicas resultantes dan $g_f/2$ para ambas leyes en todo $[0,1]$. En $\lambda=1$ la prueba cuadrática de cuatro aristas para rescate tiene holgura relativa de aproximadamente $1.60\%$, medida como uno menos la razón entre los lados de la desigualdad de determinantes.

Conservar las probabilidades exactas del banco en grado dos da la reserva óptima $\gamma_\ast$ para $(s,d)=(2,7)$. Este valor solo vale para ese par y deja intacta la cota inferior universal $\bar g$ del numerador $g^\ast$ en el teorema 3.2.

**Teorema 4.2** (reserva óptima con dos bloques y ocho vértices del banco).
Para $(s,d)=(2,7)$ la mayor reserva común a $R_h$ y $Q_\lambda$ sobre toda red admisible, para todo $h,\lambda\in[0,1]$ y toda actividad no negativa hasta rango cuatro, es
$$
\gamma_\ast=\frac{22425197419}{365142833064}.
$$
Hay igualdad en grado dos para $Q_0=R_1$. <!-- end -->

*Demostración.* Comprimimos la actividad como en la sección 4.2. Las cuatro columnas dejan espacio para cuatro filas a lo sumo en el banco. Un soporte de tamaño cuatro usa cuatro filas distintas, luego los bloques comparten exactamente dos filas y cada uno tiene una privada. Ambas privadas deben aparecer en sus propios bloques. Para llenar su segunda columna cada bloque debe usar una fila compartida.

Sean $u,e$ las actividades en las filas privada y compartida elegidas en el primer bloque y $v,f$ las del segundo. Hay cuatro probabilidades de pares. Escribamos $A$ para un par en un bloque y $B,C,D$ para pares entre bloques con cero, una y dos filas compartidas, respectivamente. Entonces
$$
J_2=A(ue+vf)+Buv+C(uf+ev)+D e f.
$$
Fijadas las inyecciones, categorías y compuertas, algunas aristas deben evitar el banco y otras requieren un rechazo en la misma fila. Promediar la probabilidad conjunta de (B.4) da los ocho polinomios de la tabla 2. Escribamos $t=\lambda$ para rescate y $t=h$ para redirección. Las marginales correspondientes son $349/1680+t/252$ y $9/56+79t/1680$.

Sea $K=(1-\gamma_\ast)p^2$ para la marginal correspondiente $p$. Expresemos $A,B,C,D,K$ en la base de Bernstein de grado dos. Un polinomio $a+bt+ct^2$ tiene coeficientes $(a,a+b/2,a+b+c)$ en esta base. Para cada una de las tres posiciones usamos las mismas letras para los cinco coeficientes en esa posición. Las comprobaciones racionales son
$$
\begin{gathered}
 B,D\ge0,\qquad (A-C)^2\le BD,\qquad 4K-2B>0,\\
 [4K-2(A+C)]^2\le(4K-2B)(4K-2D).
\end{gathered}
$$
Son las dos pruebas cuadráticas que resultan al agrupar diferencias $u-v,e-f$ y sumas $u+v,e+f$. Dan $2J_2\le K(u+e+v+f)^2$ coeficiente a coeficiente. Las funciones de la base de Bernstein son no negativas en $[0,1]$.

Para soportes de dos o tres aristas bastan las cotas de pares $77p^2/50$ dentro de un bloque y $127p^2/100$ entre bloques. Para tres aristas la probabilidad de incluirlas todas es a lo sumo $27p^3/10$. En un soporte de cuatro aristas las cotas cúbica y cuártica usadas son
$$
\begin{aligned}
J_3&\le p^3\left[\frac{44}{25}uv(e+f)+\frac{127}{50}ef(u+v)\right],\\
J_4&\le\frac{26}{5}p^4uevf.
\end{aligned}
$$
Sean $\sigma=u+v$ y $\tau=e+f$. Usando $uv\le \sigma^2/4$ y $ef\le \tau^2/4$ resulta $6J_3\le (41/50)p^3(\sigma+\tau)^3$, donde $41/50\le C_3(\gamma_\ast)$. La cota del producto para $24J_4$ usa $3(26/5)/32\le C_4(\gamma_\ast)$. Esto prueba la cota hasta rango cuatro, por encima del cual se anulan todos los coeficientes.

Para obtener igualdad usemos las dos filas privadas y una compartida distinta en cada bloque. En $\lambda=0$ tomemos las actividades
$$
(u,e,v,f)=(57358,67553,57358,67553).
$$
Los términos constantes de las filas de rescate de la tabla 2 dan $2J_2=(1-\gamma_\ast)\Lambda^2$ con $\Lambda>0$. Toda reserva común mayor falla en este emparejamiento. ∎

**Tabla 2.** Probabilidades exactas de pares $a+bt+ct^2$ en un soporte de cuatro aristas para $(s,d)=(2,7)$. El parámetro $t$ es el tiempo de la ley indicada.

| Ley | Par | $a$ | $b$ | $c$ |
|---|---|---|---|---|
| Rescate | $A$ | $1961/30240$ | $5003/2047680$ | $1/44793$ |
| | $B$ | $20929/483840$ | $4757/2866752$ | $605/37745568$ |
| | $C$ | $15553/322560$ | $27857/19111680$ | $1/89586$ |
| | $D$ | $17351/322560$ | $1/840$ | $1/80640$ |
| Redirección | $A$ | $131/3360$ | $113/5040$ | $13/3780$ |
| | $B$ | $521/20160$ | $131/8640$ | $121/53760$ |
| | $C$ | $521/20160$ | $383/20160$ | $121/35840$ |
| | $D$ | $521/20160$ | $41/1792$ | $109/21504$ |

### 4.7. Unión de ambos rangos

*Demostración del teorema 3.1.* Para $s<48$ el puente finito y el cálculo directo en $(2,7)$ dan reserva $g_f/s$. Como $a\le j-1<2s$, cada factor de $C_j(g_f/s)$ es positivo y a lo sumo el factor correspondiente de $C_j(\bar g/s)$. Para $s\ge48$ los precios de ventana cubren $u\le49/50$ y el atlas cubre $49/50\le u\le1$. La sección 4.1 trata los grados extremos y la intensidad nula. Queda probado el teorema 3.1. ∎

## 5. El testigo de grado dos y la cota superior

La red testigo tiene ocho bloques numerados $0,\dots,7$. Sus filas compartidas, denotadas por $(a,b)$ cuando la fila solicita los bloques $a$ y $b$ y la arista elegida está en el bloque $a$, son

$$
(0,1), (0,2), (1,0), (1,3), (2,4), (2,5), (3,6), (3,7).
$$

Los bloques $0$ y $1$ comparten dos filas y el resto forma un árbol. Cada bloque hoja $4,5,6,7$ tiene dos filas privadas adicionales elegidas. Cada bloque tiene dos filas salientes elegidas y una entrante, y las dieciséis aristas elegidas forman un emparejamiento (figura 2).

> **Figura 2.** Esquema del testigo del teorema 3.2. Una flecha $a\to b$ representa una fila compartida que solicita los bloques $a$ y $b$ con arista elegida en el bloque $a$. Las etiquetas indican la carga $w$ en esa arista. Las hojas llevan dos aristas privadas elegidas de carga $97/29$. Las cargas suman $2212/29$.

*(Fuente TikZ en `01_manuscript/figures/fig2es.tex`.)*

Sea $M_V$ la *matriz de déficit* de tamaño $16\times16$ de $V_1$ sobre las aristas elegidas. Sus entradas son $(M_V)_{ee}=1$ y $(M_V)_{ef}=1-\mathbb P(e,f\in V_1)/(p_ep_f)$ para $e\ne f$, donde $p_e=p_f=2/9$ es la marginal (5) en $h=1$. Las entradas se deducen de (6).

La carga $w$ de la figura 2 toma los valores $208/29$ dos veces (las aristas opuestas entre los bloques $0$ y $1$), $198/29$ dos veces (las aristas hacia los bloques de ramificación $2$ y $3$), $156/29$ cuatro veces (las aristas hacia las hojas) y $97/29$ en las ocho aristas privadas. Satisface $M_Vw=\mathbf 1$ y

$$
\sum_ew_e=\frac{2212}{29}=8\cdot\frac{553}{58}.
$$

Tomemos actividades proporcionales a $w$. Las marginales uniformes dan $\Lambda^2-2J_2^{V_1}=\Lambda^2\,w^{\mathsf T}M_Vw/(\sum_ew_e)^2=\Lambda^2/\sum_ew_e$. Por tanto $2J_2^{V_1}(w)=\Lambda^2(1-29/2212)$, un déficit de grado dos de exactamente $29/2212=(58/553)/8$. Este es el caso de igualdad de la proposición 3.3. La desigualdad general de esa proposición se reduce, tras comprimir a soportes compatibles, a formas cuadráticas locales y se certifica completando cuadrados en $45$ casos locales.

*Demostración del teorema 3.2.* La cota inferior es el teorema 3.1. Para la superior fijemos la red testigo y ampliemos el banco con vértices auxiliares aislados, tomando valores impares de $d\to\infty$. Los factores exactos de evitación del banco en $R_1$ tienden a $1$, por lo que la marginal, la intensidad y el coeficiente normalizado de grado dos de $R_1$ con carga $w$ convergen a los de $V_1$. Si $g$ es una constante común, entonces $2J_2^{R_1}(w)\le\Lambda_{R_1}(w)^2(1-g/8)$ para todo $d$ admisible y en el límite $1-29/2212\le1-g/8$. Luego $g\le8\cdot29/2212=58/553$. ∎

El testigo no permite decidir si un grado superior reduce la cota superior.

## 6. Dos bancos compartidos

Repartir la actividad entre tipos de aristas puede mejorar la reserva. Consideremos otro modelo en que cada fila tiene una columna privada y acceso a dos bancos de columnas compartidas. Bajo una condición de positividad calculamos la reserva uniforme óptima y cuantificamos la ganancia del reparto.

Tomemos $s$ filas, una columna privada por fila y dos bancos disjuntos de $d\ge s$ columnas cada uno. La fila $i$ es el centro de un bloque estrella que la une a su columna y a ambos bancos. Cada fila elige independientemente un tipo en $\{0,1,2\}$ con probabilidades fijas $p_{i,0},p_{i,1},p_{i,2}$. Para cada banco elegimos una inyección uniforme de las $s$ filas en sus $d$ columnas, independientemente del otro banco y de los tipos. Una fila de tipo $0$ usa su columna privada. Una de tipo $b\in\{1,2\}$ usa la columna que le asigna el banco $b$. La salida es un emparejamiento con marginal $p_{i,0}$ en la arista privada y $p_{i,b}/d$ en cada arista al banco $b$. Las probabilidades de tipo son parte de la ley y se fijan antes de las actividades.

Para $s=1$ la salida es una sola arista, luego $\mathbb E\prod_{e\in M}(1+zw_e)=1+z\Lambda$ y $J_j=0$ para $j\ge2$. El rango es uno y no hay restricción de reserva (esto incluye $s=d=1$). Supondremos en adelante $2\le s\le d$. Cada emparejamiento usa a lo sumo $s$ filas, luego $J_j=0$ para $j>s$.

Fijemos actividades $w\ge0$ con $\Lambda>0$ y sea $\alpha_b$ la fracción de $\Lambda$ que llevan las aristas de tipo $b$. Para una lista compatible de aristas que usa $k_1$ y $k_2$ columnas de los dos bancos, la probabilidad conjunta dividida por el producto de las marginales es

$$
D(k_1,k_2)=R_d(k_1)R_d(k_2),\qquad R_d(k)=\frac{d^k}{(d)_k},
$$

pues al fijar algunas columnas la inyección restante es uniforme sobre las libres. Con $p_e$ la marginal de la arista $e$, sorteemos $j$ aristas independientemente con probabilidades $p_ew_e/\Lambda$. Sea $m_{\boldsymbol k}$ la probabilidad de obtener filas distintas, columnas compatibles y recuentos por tipo $\boldsymbol k=(k_0,k_1,k_2)$. Entonces

$$
\frac{j!J_j}{\Lambda^j}=\sum_{\boldsymbol k}D(k_1,k_2) m_{\boldsymbol k},\qquad \sum_{\boldsymbol k}m_{\boldsymbol k}\le C_j(1/s),\qquad 0\le m_{\boldsymbol k}\le\binom{j}{k_0,k_1,k_2}\prod_{b=0}^2\alpha_b^{k_b}C_{k_b}(1/s),\tag{10}
$$

por la desigualdad de Maclaurin para las masas de fila normalizadas [15], aplicada globalmente y dentro de cada tipo.

**Teorema 6.1** (dos bancos).
Sean $2\le s\le d$ y $\gamma_0=(d-s)/(s(d-1))$.

1. La ley tiene reserva $\gamma_0$ para todas las actividades. Si cada fila tiene probabilidad positiva de usar un mismo banco, $\gamma_0$ es la mayor reserva uniforme.
2. Asignar el presupuesto $C_j(1/s)$ en orden decreciente de $D$ hasta los topes de (10) alcanza el máximo exacto de la relajación lineal con certificado dual $\zeta C_j(1/s)+\sum_{\boldsymbol k}(D-\zeta)_+b_{\boldsymbol k}$, donde $\zeta$ es el factor del último estado usado y $b_{\boldsymbol k}$ el tope.
3. Para $2\le j\le s$,

$$
\frac{j!J_j}{\Lambda^j}\le C_j(1/s)R_d(j)\Bigl[1-\frac{j-1}d\bigl(1-\alpha_1^j-\alpha_2^j\bigr)\Bigr].
$$
4. Si $\alpha_1<1$ y $\alpha_2<1$, la ganancia es estricta en cada grado $2\le j\le s$ y la mezcla de actividades tiene reserva común

$$
\gamma_0+\min_{2\le j\le s}\frac{(j-1)(1-\alpha_1^j-\alpha_2^j)/d}{\sum_{a=1}^{j-1}a/(1-a\gamma_0)} .
$$
<!-- end -->

*Demostración (esquema).* El mayor factor $D$ es $R_d(j)$ y se alcanza al asignar las $j$ columnas a un banco. Como $R_d(k+1)/R_d(k)=d/(d-k)$ crece con $k$, trasladar una columna del banco menos ocupado al más ocupado no disminuye el producto. Si se usan ambos bancos, la cota es $R_d(j-1)R_d(1)=R_d(j-1)$. Si se usa una columna privada, a lo sumo $j-1$ columnas pertenecen a los bancos y vale la misma cota. Por (10), los dos estados extremos tienen masa total a lo sumo $C_j(1/s)(\alpha_1^j+\alpha_2^j)$. Se sigue la parte 3.

La parte 1 se deduce factor a factor de $(1-a/s)/(1-a/d)=1-a(d-s)/(s(d-a))$ y la optimalidad de $s$ aristas del banco común con igual peso marginal en filas y columnas distintas, que dan exactamente $1-\gamma_0$ en grado dos. Para la parte 4, aumentar $\gamma_0$ en $\theta$ cuesta al producto a lo sumo una fracción relativa $\theta\sum_{a=1}^{j-1}a/(1-a\gamma_0)$ por $\prod(1-v_a)\ge1-\sum v_a$.

Para la parte 2 llenamos los estados en orden decreciente de $D$ hasta agotar el presupuesto. Al llegar al último factor $\zeta$, los estados con $D>\zeta$ están llenos y los de $D<\zeta$ vacíos. Así se alcanza la cota dual indicada. ∎

Al repartir la actividad por igual entre el tipo privado y ambos bancos, la asignación voraz exacta y su dual dan las reservas de la tabla 3, escritas como $g=s\gamma$. Los valores adaptativos son garantías de la relajación para esta mezcla.

**Tabla 3.** Reservas uniformes y adaptativas con dos bancos, $\alpha_0=\alpha_1=\alpha_2=1/3$.

| $s$ | $d$ | Óptimo uniforme $s\gamma_0$ | Adaptativa certificada $s\gamma$ | Grado límite |
|---|---|---|---|---|
| $16$ | $32$ | $16/31\approx0.516129$ | $34393/40000=0.859825$ | $8$ |
| $48$ | $96$ | $48/95\approx0.505263$ | $425919/500000=0.851838$ | $22$ |

## 7. Consecuencias

En toda la sección $M$ es una de las leyes $R_h$, $Q_\lambda$ del teorema 3.1 en una red de $s$ bloques de rango físico $r$, y $\gamma=\bar g/s$.

### 7.1. Sobrecarga de un conjunto fijo de aristas

**Corolario 7.1**.
Fijemos $F\subseteq E$ antes del muestreo y sean $X_F=|M\cap F|$ y $\Lambda_F=\sum_{e\in F}\mathbb P(e\in M)$. Para todo entero $k\ge1$ y todo $1\le j\le\min(k,r)$,

$$
\mathbb P(X_F\ge k)\le\min\Bigl\{1, \frac{\Lambda_F^j C_j(\gamma)}{(k)_j}\Bigr\},\qquad (k)_j=k(k-1)\cdots(k-j+1).
$$

Si $k>r$, la probabilidad es cero. <!-- end -->

*Demostración.* Tanto $J_j(\mathbf 1_F)$ como $\mathbb E\binom{X_F}{j}$ suman las probabilidades de inclusión de los subconjuntos de tamaño $j$ de $F$. En $\{X_F\ge k\}$ el coeficiente binomial es al menos $\binom kj$. La desigualdad de Markov, como en el método de momentos binomiales de [21], y el teorema 3.1 dan la cota. ∎

La cota usa las marginales reales y permite minimizar sobre $j$. Para una familia finita de recursos fijos, la suma de las cotas individuales controla la sobrecarga de cualquiera de ellos, sin exigir independencia entre recursos.

*Ejemplo.* Tomemos $48$ bloques en un ciclo. El bloque $i$ tiene una fila privada $y_i$, filas compartidas $v_{i-1},v_i$ (índices módulo $48$) y columnas $c_i^0,c_i^1$. La fila $v_i$ solicita los bloques $i$ y $i+1$. Las $96$ filas y $96$ columnas llenan un banco de $192$ vértices, luego $d=191$. Fijemos $F=\{y_ic_i^0:0\le i<48\}$, una arista por bloque.

Queremos certificar que la probabilidad de al menos $26$ aciertos es a lo sumo $2\cdot10^{-4}$. Para rescate en $\lambda=1$ la marginal es $384425/1732752$ y $\Lambda_F=384425/36099\approx10.649$. Los tres perfiles de la tabla 4 (sección 7.3) dan su mejor cota en $j=16$, pero solo la reserva del teorema 3.1 cumple el presupuesto. La figura 3 muestra las cotas cerca del mínimo.

> **Figura 3.** Cotas $\Lambda_F^jC_j(\gamma)/(26)_j$ para el ciclo de $48$ bloques, $d=191$, rescate en $\lambda=1$. La escala vertical es logarítmica. Las tres curvas tienen su mínimo en $j=16$. La horizontal indica el presupuesto $2\cdot10^{-4}$.

| $j$ | Comparación de Poisson | reserva $1/(91s)$ | reserva $\bar g/s$ |
|---|---|---|---|
| 10 | 9.7312e-04 | 9.6314e-04 | 8.9244e-04 |
| 11 | 6.4768e-04 | 6.3957e-04 | 5.8263e-04 |
| 12 | 4.5982e-04 | 4.5292e-04 | 4.0494e-04 |
| 13 | 3.4976e-04 | 3.4357e-04 | 3.0095e-04 |
| 14 | 2.8652e-04 | 2.8060e-04 | 2.4040e-04 |
| 15 | 2.5426e-04 | 2.4822e-04 | 2.0763e-04 |
| 16 | 2.4615e-04 | 2.3948e-04 | 1.9525e-04 |
| 17 | 2.6213e-04 | 2.5409e-04 | 2.0156e-04 |
| 18 | 3.1017e-04 | 2.9948e-04 | 2.3075e-04 |
| 19 | 4.1288e-04 | 3.9701e-04 | 2.9659e-04 |
| 20 | 6.2812e-04 | 6.0134e-04 | 4.3482e-04 |
| 21 | 1.1148e-03 | 1.0624e-03 | 7.4224e-04 |
| 22 | 2.3744e-03 | 2.2519e-03 | 1.5174e-03 |

*(Datos de la figura, grados 10–22. El PDF los muestra en escala logarítmica a partir de `01_manuscript/figures/fig3.tex`.)*

### 7.2. Composición por etapas

En la etapa $i$ fijamos una red admisible de $s_i\ge1$ bloques y un recurso $F_i$ antes de muestrear. Sean $M_i$ la salida marcada, $X_i=|M_i\cap F_i|$, $\mu_i=\sum_{e\in F_i}\mathbb P(e\in M_i)$ y $q_i=s_i/\bar g$. El teorema 3.1 da $\mathbb E\binom{X_i}{j}\le\mu_i^jC_j(1/q_i)/j!$ hasta el rango físico, y $X_i\le2s_i$.

Para polinomios en $z$ escribimos $P\preceq Q$ si cada coeficiente de $P$ es a lo sumo el correspondiente de $Q$.

**Proposición 7.2** (composición).
Sean $s_i$ y $\mu_i$ deterministas.

1. Si los $X_i$ son independientes, $N_i=\lceil q_i\rceil$, $N=\sum_iN_i$ y $\mu=\sum_i\mu_i$, entonces

$$
\mathbb E\binom{\sum_iX_i}{j}\le\binom Nj\Bigl(\frac\mu N\Bigr)^j=\frac{\mu^j}{j!}C_j(1/N)\qquad(0\le j\le N).
$$

Lo mismo vale para etapas dependientes si, condicionando en cada historia previa de probabilidad positiva, cada $X_i$ tiene el perfil anterior con los mismos valores deterministas $s_i$, $\mu_i$ y tope $2s_i$.
2. (Presupuesto predecible.) Supongamos que $N_i\in\mathbb N$ se elige antes de la etapa $i$ según la historia, que $\mathbb E[(1+z)^{X_i}\mid\mathcal F_{i-1}]\preceq(1+\rho z)^{N_i}$ para un $\rho\ge0$ fijo y que los presupuestos enteros restantes $\beta_i$, determinados por la historia hasta la etapa $i$, satisfacen $0\le\beta_i\le\beta_{i-1}-N_i$ con $\beta_0$ determinista. Entonces $\mathbb E[(1+z)^{\sum_{i\le m}X_i}]\preceq(1+\rho z)^{\beta_0}$.
3. (Tasa común.) Bajo las hipótesis de la parte 1 (etapas independientes o la versión condicional indicada), si $\mu_i/q_i=\rho$ para todo $i$, entonces para cada $j\ge1$ con $j-1\le\min_iq_i$,

$$
\mathbb E\binom{\sum_iX_i}{j}\le\rho^j\binom{\sum_iq_i}{j}=\frac{(\sum_i\mu_i)^j}{j!} C_j\Bigl(\frac{\bar g}{\sum_is_i}\Bigr).
$$
<!-- end -->

*Demostración (esquema).* Como $2s_i<q_i\le N_i$, todos los factores pertinentes son no negativos y $\mathbb E[(1+z)^{X_i}]\preceq(1+\mu_iz/N_i)^{N_i}$. Multiplicamos la desigualdad condicional por $(1+z)^{X_1+\dots+X_{i-1}}$, que tiene coeficientes no negativos y está determinado por la historia. Al iterar acotamos el polinomio de carga por el producto de los mayorantes de etapa. Sus coeficientes son sumas simétricas elementales de $N$ números no negativos con suma $\mu$, máximas cuando todas las entradas valen $\mu/N$. En efecto, entre los maximizadores elijamos uno de mínima suma de cuadrados. Promediar dos entradas distintas conserva su suma, aumenta su producto y no reduce la suma simétrica.

Para la parte 2 procedemos hacia atrás. El presupuesto tras la etapa $i$ permite el factor $(1+\rho z)^{\beta_i}$. Multiplicar por la cota condicional de la etapa cuesta a lo sumo $N_i$ potencias adicionales, y $\beta_i+N_i\le\beta_{i-1}$.

La parte 3 sustituye $N_i$ por la capacidad real $q_i$ mediante los coeficientes binomiales generalizados, no negativos bajo la condición de grado, y la identidad generalizada de Vandermonde obtenida de $\prod_i(1+z)^{q_i}=(1+z)^{\sum_iq_i}$. ∎

La desigualdad de Markov divide cada cota por $\binom kj$ para el suceso $\sum_iX_i\ge k$, imposible si $k$ supera la suma de los rangos de los recursos.

*Ejemplo.* Ejecutemos dos rescates independientes en $\lambda=1$ sobre copias del ciclo de $48$ bloques, cada una con $\mu_i=384425/36099$. Para el suceso $X_1+X_2\ge52$ los $52$ grados son admisibles para la tasa común. Ambas composiciones de la tabla 4 certifican el presupuesto $7\cdot10^{-8}$. La reserva $1/(91s)$ es insuficiente.

### 7.3. Cargas ponderadas

**Proposición 7.3**.
Fijemos costos $c_e\ge0$ antes del muestreo y sea $W=\sum_{e\in M}c_e$. Para $t\ge0$ sea $\Lambda(t)=\sum_e\mathbb P(e\in M)(e^{tc_e}-1)$. Para todo $b\in\mathbb R$ y $t\ge0$,

$$
\mathbb P(W\ge b)\le\min\Bigl\{1, e^{-tb}\sum_{j=0}^r\frac{\Lambda(t)^j}{j!}C_j(\gamma)\Bigr\}.
$$

Con $N=\lceil s/\bar g\rceil$ también puede usarse el mayorante $e^{-tb}(1+\Lambda(t)/N)^N$. Si $\Lambda(t)>0$, la suma es estrictamente menor que $e^{\Lambda(t)}$. <!-- end -->

*Demostración.* Con $w_e(t)=e^{tc_e}-1\ge0$ vale $e^{tW}=\prod_{e\in M}(1+w_e(t))$ en cada resultado. Tomar esperanzas y acotar cada $J_j(w(t))$ por el teorema 3.1 da la suma. La desigualdad de Markov aplicada a $e^{tW}$ da la cola como en [17]. El mayorante con $N$ se sigue de la comparación de coeficientes de la proposición 7.2 en $z=1$. ∎

*Ejemplo.* En el mismo rescate asignemos costo $1$ a $24$ aristas del recurso, costo $2$ a las otras $24$ y costo $0$ al resto. Sean $X$ e $Y$ los aciertos respectivos en los dos conjuntos de costo positivo. Así $W=X+2Y$. Con $u=e^t=7/4$ obtenemos $\Lambda(t)=45\Lambda_F/32$ y el recurso tiene rango a lo sumo $48$. Para $W\ge42$ la cota con reserva es inferior a $0.000160249<9/50000$.

Para los mismos costos sea $F(u)=u^{-42}\exp(x(u))$, donde $x(u)=\Lambda_F(u+u^2-2)/2$. La derivada de $\log F$ tiene el signo de $\Lambda_F u(2u+1)-84$, estrictamente creciente para $u\ge1$. La mejor cota exponencial de Poisson es por tanto
$$
F(u_*),\qquad u_*=\frac{\sqrt{1+672/\Lambda_F}-1}{4},\qquad
0.000197756<F(u_*)<0.000197757.
$$
Para comprobarlo con racionales tomemos $l=1.75161511328$ y $h=1.75161511329$. Al sustituir en el criterio de la derivada obtenemos $l<u_*<h$. Con $S(x)=\sum_{k=0}^{80}x^k/k!$, acotamos $F(u_*)$ por abajo por $S(x(l))/h^{42}$ y por arriba por
$$
l^{-42}\left(S(x(h))+\frac{x(h)^{81}}{81!(1-x(h)/82)}\right).
$$
El resto se acota por una serie geométrica. Estas cotas dan el intervalo indicado, situado por encima del presupuesto $9/50000$.

*Un solo coeficiente.* Podemos mejorar la cota eligiendo las actividades de ambos conjuntos antes de aplicar el teorema 3.1. Asignemos a las aristas de costo $1$ actividad $25$, a las de costo $2$ actividad $69$ y a las demás actividad cero. Los costos siguen definiendo el suceso. Las actividades determinan el estadístico
$$
H(x,y)=[z^{16}](1+25z)^x(1+69z)^y
=\sum_{i=0}^{16}\binom xi\binom y{16-i}25^i69^{16-i}.
$$
En $X+2Y\ge42$ tenemos $Y\ge9$, pues $X\le24$. Para $9\le Y\le21$ el par $(X,Y)$ domina a $(42-2Y,Y)$ coordenada a coordenada. Para $Y>21$ domina a $(0,21)$. El coeficiente es no decreciente en ambas coordenadas. Sustituir en la suma finita da
$$
\min_{9\le y\le21} H(42-2y,y)=H(0,21)=\binom{21}{16}69^{16}.
$$
Aquí $y$ recorre los enteros. Cada grupo aporta $\Lambda_F/2$ antes de ponderar, por lo que la intensidad de estas actividades es $47\Lambda_F$. La esperanza de $H(X,Y)$ es exactamente el coeficiente de inclusión de orden dieciséis. La desigualdad de Markov y el teorema 3.1 dan
$$
\mathbb P(W\ge42)\le
\frac{(47\Lambda_F)^{16}C_{16}(\bar g/48)}
     {16!\binom{21}{16}69^{16}}
<0.000109462.
$$
Esta elección reduce la cota en $u=7/4$ en aproximadamente un $31.7\%$. El cálculo da una elección factible de actividades y grado.

*Combinación de dos coeficientes.* Un solo coeficiente debe ser grande en cada punto de la frontera del suceso. También podemos sumar dos estadísticos no negativos y acotar la suma por abajo. Así uno compensa los valores pequeños del otro.

**Proposición 7.4**.
Consideremos la ley de rescate en $\lambda=1$ en cualquier red admisible de $48$ bloques y $192$ vértices del banco. Fijemos antes del muestreo dos conjuntos disjuntos $F_1,F_2$ de $24$ aristas cada uno. Si $X=|M\cap F_1|$ y $Y=|M\cap F_2|$, entonces

$$
\mathbb P(X+2Y\ge42)<\frac{99537}{10^9}<10^{-4}.
$$

<!-- end -->

*Demostración.* Para actividades $a,b\ge0$ en $F_1,F_2$, respectivamente, y cero fuera de ellos, definamos

$$
H_j(a,b;x,y)=[z^j](1+az)^x(1+bz)^y
=\sum_{i=0}^j\binom xi\binom y{j-i}a^ib^{j-i}.
$$

La disjunción da este producto en cada resultado. Cada arista tiene marginal $p=384425/1732752$, luego la intensidad es $24p(a+b)$. Por el teorema 3.1, para $1\le j\le96$,

$$
\mathbb E H_j(a,b;X,Y)\le U_j(a,b)
:=\frac{[24p(a+b)]^j}{j!}C_j(\bar g/48).
$$

Tomemos $T(x,y)=23H_{15}(8,27;x,y)+H_{16}(11,29;x,y)$. Ambos sumandos son no negativos y no decrecientes en cada recuento. Si $x+2y\ge42$ y $0\le x,y\le24$, sea $k=\min(y,21)$. Entonces $9\le k\le21$ y $(x,y)$ domina a $(42-2k,k)$ coordenada a coordenada. Evaluar las dos sumas finitas en estos trece pares enteros da

$$
D:=\min_{9\le k\le21}T(42-2k,k)=T(10,16)=8467462375634925211258866055.
$$

Así $D\mathbf 1_{\{X+2Y\ge42\}}\le T(X,Y)$. Tomando esperanzas obtenemos

$$
\mathbb P(X+2Y\ge42)
\le\frac{23U_{15}(8,27)+U_{16}(11,29)}{D}
<\frac{99537}{10^9}.
$$

Ambos estadísticos usan la misma muestra. Basta la linealidad de la esperanza. ∎

En el ejemplo anterior la cota de dos coeficientes es aproximadamente un $9.07\%$ menor que la de uno. El suceso y la ley de salida son los mismos en ambos cálculos.

**Tabla 4.** Cotas de cola en el ciclo de $48$ bloques para $d=191$, $\lambda=1$ y $\Lambda_F=384425/36099$. El mínimo de Poisson pertenece al intervalo abierto indicado. Las demás cotas se redondean hacia fuera. Las dos últimas filas usan los mismos costos con actividades distintas.

| Suceso y presupuesto | Información | Grado | Cota |
|---|---|---|---|
| $X_F\ge26$, tope $2\cdot10^{-4}$ | Comparación de Poisson | $j=16$ | $0.000246154190$ |
|  | reserva $1/(91s)$ | $j=16$ | $0.000239475963$ |
|  | reserva $\bar g/s$ | $j=16$ | $\mathbf{0.000195248083}$ |
| $X_1+X_2\ge52$, tope $7\cdot10^{-8}$ | reserva $1/(91s)$ | $j=31$ | $>9.063413\cdot10^{-8}$ |
|  | capacidades enteras $N_1=N_2=524$ | $j=32$ | $<6.010737\cdot10^{-8}$ |
|  | tasa común | $j=32$ | $<\mathbf{6.005924\cdot10^{-8}}$ |
| $W\ge42$, tope $9/50000$ | mínimo de Poisson | — | $(0.000197756,0.000197757)$ |
|  | reserva $\bar g/s$, $u=7/4$ | — | $<\mathbf{0.000160249}$ |
|  | actividades $25,69$ | $j=16$ | $<\mathbf{0.000109462}$ |
|  | Proposición 7.4 | $15,16$ | $<\mathbf{0.000099537}$ |

Las dos últimas filas también valen para cualquier red admisible del mismo tamaño y dos conjuntos disjuntos cualesquiera de $24$ aristas cada uno. El ciclo es un caso concreto.

## 8. Formalización y reproducibilidad

El teorema 3.1 cuantifica tanto sobre la red como sobre la actividad. En Lean los tipos de aristas, bloques, filas y vértices del banco son finitos y pueden pertenecer a cualquier universo. Los datos de incidencia especifican las tres filas y dos columnas de cada bloque. Una inclusión identifica los vértices físicos con vértices distintos del banco. Cada conclusión usa la intensidad de la ley de salida en el tiempo elegido. Las dos cotas del teorema 3.2 valen en todo universo al elevar el testigo de ocho bloques.

La prueba del teorema 3.1 combina el puente finito con la cobertura de la sección 4.5. Verifica las desigualdades racionales por reducción en el núcleo. Las estimaciones de cuadratura y transporte explican cómo hallar certificados. Lean verifica directamente las desigualdades de extremos y de Bernstein de cada registro. Para $(2,7)$ esta prueba usa las cotas de inclusión en $g_f/2$. La prueba independiente del teorema 4.2 usa la identidad exacta del banco y las probabilidades de la tabla 2.

**Cálculos de referencia separados.** Los siguientes recuentos describen otra partición. No intervienen en la prueba de Lean ni se suman a los de las secciones 4.5 y 4.6.

El cálculo de referencia usa $1938$ registros, con $1375$ transportes constantes, $33$ afines, $509$ perfiles calculados directamente en el objetivo y $21$ perfiles con saltos de precio. Un verificador racional independiente cubre $1254$ celdas de densidad. Certo Math 0.40.0 [3] cubre $3544$ cajas terminales y verifica $2{,}027{,}127$ hojas polinómicas.

El verificador de referencia cubre $2209$ rayos y $80$ ternas residuales $(s,d,j)$. Nueve ternas requieren en total $23$ intervalos de rescate y las comprobaciones de redirección correspondientes. El verificador eleva al cuadrado la razón $K_j^\ast(H_\lambda b_\lambda/p_Q)^jU_j/C_j(g_f/s)$ para eliminar la raíz cuadrada en $H_\lambda$. El mayor cociente residual al cuadrado es inferior a $0.9999969$, en $(4,13,2)$. Los márgenes son aproximadamente $3.2\cdot10^{-6}$ para el cuadrado y $1.6\cdot10^{-6}$ para la razón. Ambos corresponden a esta comparación en $g_f$. Solo para $s\le6$ se necesitan los tres comparadores en este cálculo.

Las pruebas usan Lean 4 [13], versión `v4.35.0-rc3`, y Mathlib [11] en la revisión `c55e6e786f49471c72fbddbec5415808896aec1e`. La definición de la masa de inclusión de un emparejamiento perfecto uniforme proviene del complemento formal de [22], registrado como `PALOMAR-2026-12-11-000022`. La comparación uniforme sin atlas da la reserva de referencia $1/(91s)$ de las tablas 1 y 4.

El [desarrollo en Lean](https://github.com/jtraverso/poisson-reserves-stability/tree/10d06090f97a1b0be074efcdfdd79296c249807c) combina el [rango finito](https://github.com/jtraverso/poisson-reserves-stability/tree/6578df31134bc28c590dac5005ec844aa86a47ed) y el [rango del atlas](https://github.com/jtraverso/poisson-reserves-stability/tree/6a7faa7a5dce06d611a1282211250f5751ab0a2b) como en la sección 4.7. La prueba del teorema 3.1 usa ambos rangos en un solo argumento. El [resultado registrado para dos bloques](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000013) corresponde al teorema 4.2.

La [compilación y auditoría](https://github.com/jtraverso/poisson-reserves-stability/actions/runs/52134293688) comparó los tipos impresos íntegros de las $23$ declaraciones objetivo con sus especificaciones. La auditoría de axiomas cubrió $120$ declaraciones distintas de la solución, incluidas las pruebas de ambas cotas de coeficientes de la tabla 4. Cada una depende a lo sumo de los tres axiomas estándar de Lean del apéndice A. Las pruebas ponderadas parten de la ley de rescate y sus marginales exactas. Cálculos racionales separados comprueban las sumas finitas y las desigualdades finales.

## 9. Preguntas abiertas

Sabemos que $\bar g\le g^\ast\le58/553$. Un testigo de grado superior o un déficit de grado dos menor en un banco finito podría reducir la cota superior. Por otra parte, la menor holgura del atlas de referencia se da cerca de $x=0$ y $t\approx0.46$, donde los precios integrados y la reserva determinan el margen.

¿Podemos mejorar $\bar g$ para bancos suficientemente grandes? El cargo de (8) es de orden $d^{-2}$, pero la sección 5 aún da el techo límite $58/553$. Una cota superior para un banco fijo exigiría otro argumento.

También queda abierto si separar filas privadas y compartidas en una red $K_{3,2}$ da mayor reserva, como la separación de tipos en el teorema 6.1.

## Apéndice A. Correspondencia con el desarrollo en Lean

Los nombres de la tabla 5 son relativos a `PoissonReserve.Paper1`, salvo `R019` y `R020`, relativos a `PoissonReserve`. La prueba `paper1_main2` es la que usa el punto de entrada `paper1_main`. En el teorema 4.2 las cotas son polimórficas en universos. El enunciado de máximo usa el testigo concreto en `Type 0`.

El punto de entrada `PoissonReserveSolution` importa el teorema principal y los resultados sobre el límite del banco, la relajación lineal, la cota adaptativa, los ejemplos numéricos y las dos cotas ponderadas. La auditoría de axiomas cubre $120$ declaraciones distintas, incluidas las $23$ cuyos tipos se cotejaron íntegramente con las especificaciones. Solo aparecen los axiomas estándar `propext`, `Classical.choice` y `Quot.sound`.

**Tabla 5.** Declaraciones seleccionadas del código Lean. El índice de declaraciones que acompaña a la guía formal enumera las comprobaciones individuales de axiomas. El lema de (7) figura en el código sin ser objetivo separado de la auditoría.

| Resultado | Contenido | Declaraciones de Lean |
|---|---|---|
| 2.1, 2.2 | Marginales exactas | `R019.markedRedirection_marginal_exact`, `R019.markedPath_marginal_nat` |
| §2.4 | Techo marginal | `R020.markedArchitecture_poisson_optimum_91` |
| 3.1 | Reserva universal | `paper1_main2` |
| 3.2 | Intervalo universal | `WitnessP8Univ.optimal_common_constant_interval_univ` |
| 3.3 | Grado dos | `Gamma2.physical_gamma2`, `Gamma2.gamma2_optimal` |
| §4.2 | Transferencia | `rescue_from_auxiliary`, `redirection_from_auxiliary` |
| (7) | Compuertas | `markedPath_gate_aware_comparison` |
| (8) | Cargo del banco | `gateAwareCost_bound` |
| 4.1 | Contracción | `contraction_principle`, `uniform_contraction` |
| §4.5 | Ventana cálida | `WarmMerge2.warm_obligation2`, `SectionFour.warmTreeUsedRecords` |
| §4.6 | Puente finito | `RayCert.finiteBridge`, `SectionFour.finiteBridgeRows_interval_count` |
| 4.2 | Reserva óptima | `rescue27_exact_reserve`, `redirection27_exact_reserve`, `twoBlockOptimalReserve_isGreatest` |
| §5 | Testigo y límite | `WitnessP8.aux_degree_two_exact`, `WitnessP8.witness_normalized_tendsto` |
| 6.1 | Dos bancos | `TwoBanks.twoBank_uniform_optimal`, `TwoBanks.twoBank_adaptive_reserve`, `LP.lp_exact` |
| 7.1 | Sobrecarga | `FactorialReserve.overload` |
| 7.2 | Composición | `composed_binomial_moment`, `futureLoad_adaptive_budget`, `composed_common_rate_moment` |
| 7.3 | Cargas ponderadas | `FactorialReserve.weighted_load`, `FactorialReserve.weighted_load_lt_poisson` |
| §7.3 | Un coeficiente | `weighted_example_r3` |
| 7.4 | Dos coeficientes | `WeightedPair.eventBound`, `WeightedPair.combine`, `weighted_example_pair` |
| §7 | Ciclo | `exists_network_48_192`, `cycle_overload`, `cycle_composition`, `cycle_weighted` |
| B.2, B.3 | Ley de entrada | `R019.markedJoint_factorization`, `R019.inputLaw_inclusion_formula`, `R019.markedJoint_conditional_independence` |
| B.4 | Una arista | `R019.markedInput_formula4_given_P` |
| B.5 | Comparación | `R019.marked_bank_requirement_density_domination` |
| (B.4) | Masa exacta | `marked_bank_exact`, `physicalRequirement_exact_mass` |

## Apéndice B. Construcción de la entrada prescrita

En lo sucesivo, $\mathfrak M(V)$ denota el conjunto de emparejamientos perfectos de $V$, $|V|=d+1$, y el banco $T$ es uniforme en $\mathfrak M(V)$. Para $r\le(d+1)/2$ definimos

$$
\pi_r(d)=\prod_{u=0}^{r-1}(d-2u)^{-1},\qquad A_k(D)=\sum_{\ell=0}^{k}(-1)^\ell\binom k\ell\pi_\ell(D).
$$

Si $f_1,\dots,f_r$ son pares disjuntos de $V$, entonces $\mathbb P(f_1,\dots,f_r\in T)=\pi_r(d)$. Condicionalmente a este suceso, $T$ sin esos pares es un emparejamiento perfecto uniforme de los $d+1-2r$ vértices restantes, por lo que para otros $k$ pares disjuntos $g_1,\dots,g_k$,

$$
\mathbb P\bigl(f_1,\dots,f_r\in T,\ g_1,\dots,g_k\notin T\bigr)=\pi_r(d)\,A_k(d-2r)\tag{B.1}
$$

por inclusión y exclusión. En particular $\mathbb P(e\in T)=1/d$ y $\mathbb P(e,e'\in T)=1/(d(d-2))$ para pares disjuntos $e,e'$.

### B.1. Ley conjunta de $(T,P)$

Sean $\xi=(U,Z,G)$ las variables auxiliares de la sección 2.2. Aquí $U=(U_i)_i$ son inyecciones uniformes independientes $U_i:C_i\to D_i$, $Z(v)$ es la categoría de la fila $v$ y $G=(G_i)_i$ son las compuertas, todas independientes con ley producto $w(\xi)$. Las *filas propias* del bloque $i$ son

$$
R_i(\xi)=\{v\in U_i(C_i):\ Z(v)=i,\ G_i=1\},
$$

de modo que $|R_i|\le2$, cada fila es propia de un bloque a lo sumo y $N_0(\xi)=\{U_i(c)c:\ U_i(c)\in R_i(\xi)\}$. Sea $\tau_i$ la transposición de las columnas de $C_i$. Sustituir $U_i$ por $U_i\circ\tau_i$ preserva la imagen $U_i(C_i)$ y por tanto $R_i$. Solo invierte la asignación de las filas propias a las columnas.

**Definición B.1** (entrada prescrita). Sorteamos $\xi\sim w$ e independientemente $T$ uniforme en $\mathfrak M(V)$. Dado $(\xi,T)$, elegimos independientemente para cada bloque una orientación $\varepsilon_i\in\{\mathrm{id},\tau_i\}$ uniforme entre aquellas para las cuales $U_i\circ\varepsilon_i$ contiene toda arista de $T\cap(R_i\times C_i)$. Sean $\xi'=(U\circ\varepsilon,Z,G)$ y

$$
P=N_0(\xi'),\qquad M_0=\bigcup_i T\cap(R_i\times C_i).
$$

<!-- end -->

Siempre hay una orientación admisible. Las aristas de $T$ en $R_i\times C_i$ forman un emparejamiento entre dos filas propias a lo sumo y las dos columnas, realizado por $U_i$ o $U_i\circ\tau_i$. Si $R_i\ne\varnothing$ hay dos orientaciones admisibles cuando $T\cap(R_i\times C_i)=\varnothing$ y una en otro caso. Si $R_i=\varnothing$, ambas son admisibles. Equivalentemente, $P\cap(R_i\times C_i)$ completa uniformemente $T\cap(R_i\times C_i)$ hasta una inyección de $R_i$ en $C_i$. Las filas propias son independientes del banco y la extensión es uniforme entre las asignaciones compatibles con él. Se conservan las filas propias, $R_i(\xi')=R_i(\xi)$, y toda orientación admisible da

$$
P\cap T=M_0 .\tag{B.2}
$$

En efecto, una arista de $P\cap T$ pertenece al rectángulo $R_i\times C_i$ de su bloque y recíprocamente la extensión conserva toda arista de $T\cap(R_i\times C_i)$.

Para un emparejamiento $P$ así obtenido, sean $R_i$ las filas cubiertas por $P_i=P\cap E_i$ y definamos, para $T\in\mathfrak M(V)$,

$$
\kappa_i(T;P)=\begin{cases}2,&P_i\cap T\ne\varnothing,\\0,&T\cap(R_i\times C_i)\not\subseteq P_i,\\1,&\text{en otro caso}.\end{cases}
$$

Los primeros dos casos se excluyen. Si $P_i=\varnothing$ entonces $\kappa_i\equiv1$.

**Lema B.2** (densidad conjunta). El par $(\xi',T)$ tiene ley

$$
\mathbb P(\xi'=x,\ T=t)=w(x)\,|\mathfrak M(V)|^{-1}\prod_i\kappa_i\bigl(t;N_0(x)\bigr).
$$

<!-- end -->

*Demostración.* La aplicación $(\xi,\varepsilon)\mapsto(\xi\circ\varepsilon,\varepsilon)$ es una involución y $w(\xi\circ\varepsilon)=w(\xi)$ por la uniformidad de $U_i$. Fijemos $(x,t)$. Cada $\varepsilon$ tiene una única preimagen $\xi=x\circ\varepsilon$ con las mismas filas propias e imágenes que $x$. El conjunto admisible del bloque $i$ es por tanto el mismo para $\xi$ y para $x$, y $\varepsilon_i$ se elige con probabilidad $\mathbf 1\{\text{admisible}\}/a_i$, donde $a_i\in\{1,2\}$ cuenta las orientaciones admisibles. Sumando sobre los $2^s$ vectores $\varepsilon$ resulta $w(x)|\mathfrak M(V)|^{-1}\prod_i 2\,\mathbf 1\{x_i\text{ admisible}\}/a_i$. Por los casos anteriores, $2\,\mathbf 1\{\cdot\}/a_i=\kappa_i(t;N_0(x))$. ∎

**Lema B.3** (marginales y estructura condicional).
(a) $\xi'$ tiene ley $w$ y $T$ es uniforme.
(b) $P$ tiene las probabilidades de inclusión (3).
(c) Dado $P$, las variables $\xi'$ y $T$ son independientes. La ley condicional de $\xi'$ es la posterior $w(x)\mathbf 1\{N_0(x)=P\}/\mathbb P(N_0=P)$ de la sección 2.2 y la de $T$ es $|\mathfrak M(V)|^{-1}\prod_i\kappa_i(\cdot;P)$.

<!-- end -->

*Demostración.* (a) La ley de $T$ no cambia al completar, por lo que es uniforme. Para $\xi'$ basta que $\mathbb E\prod_{i\in S}\kappa_i(T;P)=1$ para $T$ uniforme, $P$ fijo y todo conjunto $S$ de bloques. El reetiquetado $T\mapsto\tau_iT$ preserva la ley uniforme, deja intacto $\kappa_j$ para $j\ne i$ y satisface $\kappa_i(T)+\kappa_i(\tau_iT)=2$. Promediar sobre el par $\{T,\tau_iT\}$ elimina el factor $\kappa_i$ y concluimos por inducción sobre $|S|$.

(b) Por (a), $P=N_0(\xi')$ con $\xi'\sim w$, la representación de la sección 2.2. La fórmula (3) se sigue del cálculo dado allí.

(c) En el lema B.2 el factor $\prod_i\kappa_i$ depende de $x$ solo a través de $N_0(x)=P$, por lo que la densidad conjunta se factoriza como $[w(x)\mathbf 1\{N_0(x)=P\}]\cdot[\prod_i\kappa_i(t;P)]$ en el suceso $\{N_0(\xi')=P\}$. ∎

La parte (c) muestra que la construcción con entrada observada de la sección 2.2 da la misma ley conjunta que la definición B.1. Dado $(T,P)$, sorteamos las auxiliares según la posterior sin consultar $T$. En concreto, si $L(t,p)$ es la ley de $(T,P)$ y $K_p$ el núcleo posterior, entonces $L(t,p)K_p(x)$ es la ley de $(T,P,\xi')$. Las uniformes de rescate y redirección se sortean independientemente de $(T,P,\xi')$. Así todo suceso construido a partir de $(P,\xi')$ y estas uniformes es condicionalmente independiente de $T$ dado $P$.

Podemos explicitar la posterior. Con $\phi_v=1-\tfrac12\sum_i\mathbf 1\{G_i=1,\ v\in U_i(C_i)\}$ para una fila $v$ libre en $P$, y $\phi_v=\tfrac12\mathbf 1\{G_i=1,\ vc\in U_i\}$ si $vc\in P_i$, se tiene $\mathbb P((U_i,G_i)_i\mid P)\propto\prod_iw_i(U_i,G_i)\prod_v\phi_v$, tras lo cual las categorías se sortean independientemente fila por fila.

La ley marginal de $P$ en (3) también se deduce directamente de las filas propias. El par $(U_i(C_i),G_i)$ induce cuatro estados equiprobables por bloque, uno de compuerta cerrada y tres según la fila omitida con compuerta abierta. Así la probabilidad de que cada fila $v$ de un conjunto $A$ sea propia de un bloque solicitado prescrito $i(v)$ es $4^{-|A|}$ si a ningún bloque se le prescriben tres filas, y cero en otro caso. Dadas las filas propias, las asignaciones de columnas son uniformes e independientes entre bloques, lo que aporta $\prod_i(2)_{k_i}^{-1}$.

### B.2. Inclusión condicional de una arista en el banco

**Lema B.4** (fórmula (4)). Sea $e=uc$ una arista física del bloque $i$ con extremos libres en $P$. Entonces $|P_i|\le1$ y

$$
\mathbb P(e\in T\mid P,\xi')=\mathbb P(e\in T\mid P)=\frac1d\Bigl(1+\frac{\mathbf 1_{\{|P_i|=1\}}}{d-2}\Bigr).
$$

<!-- end -->

*Demostración.* El lema B.3(c) da la primera igualdad y expresa la probabilidad como $\mathbb P(e\in T\mid P)=\mathbb E[\mathbf 1\{e\in T\}\prod_j\kappa_j(T;P)]$ para $T$ uniforme. Para $j\ne i$ el reetiquetado $\tau_j$ fija $u$ y $c$, por lo que el argumento de pares del lema B.3(a) elimina $\kappa_j$. Si $P_i=\varnothing$, entonces $\kappa_i\equiv1$ y la probabilidad es $\mathbb P(e\in T)=1/d$. Si $P_i=\{wc'\}$ con $w\ne u$ y $C_i=\{c,c'\}$, en $\{e\in T\}$ la fila $w$ no puede emparejarse con $c$. Por tanto $\kappa_i=1+\mathbf 1\{wc'\in T\}$ y la probabilidad es $\mathbb P(e\in T)+\mathbb P(e,wc'\in T)=1/d+1/(d(d-2))$ por (B.1). ∎

Por consiguiente, para toda extensión $N\supseteq P$ generada a partir de $(P,\xi')$ y uniformes independientes, la reparación segura $N\setminus(T\setminus P)$ pierde exactamente $[\mathbb P(e\in N)-\mathbb P(e\in P)]/d+\mathbb P(e\in N\setminus P,\ |P_i|=1)/(d(d-2))$ en cada arista $e$ del bloque $i$. La proposición 2.1 usa así el lema B.4.

### B.3. Propiedad conjunta usada en la comparación (7)

Fijemos las auxiliares $\xi'$ y un emparejamiento $S\subseteq E$ realizado por las inyecciones. En una inclusión $S\subseteq Q_\lambda$, cada arista de $S$ es retenida ($\in P$), un requisito *ordinario* o un *objetivo de rescate*. Un requisito ordinario es una arista de las inyecciones que debe evitar el banco. Un objetivo de rescate exige que la otra arista de inyección de su fila $f$, su *disparador*, pertenezca al banco. Sean $O$ el conjunto de requisitos ordinarios y $F$ el de disparadores. Los determina $\xi'$, incluidas las compuertas, y en cada trayectoria satisfacen las siguientes propiedades.

1. Los $|F|+|O|\le|S|$ pares de $F\cup O$ son disjuntos en vértices.
2. El bloque de origen de cada disparador cumple $R_i=\varnothing$. En efecto, el disparador es la arista elegida por la categoría de la fila en un bloque cuya compuerta $G_i$ estaba cerrada.
3. La columna de un requisito ordinario no está cubierta por $P$ y su fila no es propia de ningún bloque.

**Lema B.5** (cota condicional del banco). Bajo 1–3, con $r=|F|$ y $k=|O|$,

$$
\mathbb P\bigl(F\subseteq T,\ O\cap T=\varnothing\ \bigm|\ P,\xi'\bigr)\le\pi_r(d)\,A_k(d-2r).\tag{B.3}
$$

Si además $d+1=2n$, $2\le j\le n$ y $|S|\le j$, entonces $A_k(d-2r)\le q^k$ con $q=1-a$ como en la sección 4.2. Así el lado izquierdo es a lo sumo $\pi_r(d)q^k$. <!-- end -->

*Demostración.* Por el lema B.3(c) el lado izquierdo es $\mathbb E[\mathbf 1_{\mathcal A}\prod_i\kappa_i(T;P)]$ para $T$ uniforme, donde $\mathcal A=\{F\subseteq T,\ O\cap T=\varnothing\}$. Eliminamos los factores bloque a bloque tratando el producto restante como peso no negativo. Si $R_i=\varnothing$, entonces $\kappa_i\equiv1$. Si $R_i\ne\varnothing$ y ningún requisito ordinario tiene columna en $C_i$, entonces $\tau_i$ fija cada extremo de $F\cup O$ por 2 y porque las filas no son columnas. Por tanto $\tau_i$ preserva $\mathcal A$ y los demás factores, y el argumento de pares elimina $\kappa_i$ con igualdad.

En otro caso algún $g=xc\in O$ tiene $c\in C_i$. Por 3, $c$ está libre, luego $R_i=\{y\}$ con $P_i=\{yc'\}$. Por 1, $g$ es el único requisito con columna en $C_i$. Sea $W$ el indicador de los demás requisitos multiplicado por los factores restantes. $W$ es invariante bajo $\tau_i$ y no negativo, y

$$
\mathbb E[W\kappa_i\mathbf 1\{g\notin T\}]=\mathbb E[W]-\mathbb E[W\kappa_i\mathbf 1\{g\in T\}]\le\mathbb E[W\mathbf 1\{g\notin T\}].
$$

Aquí $\mathbb E[W\kappa_i]=\mathbb E[W]$ por el argumento de pares y $\kappa_i=1+\mathbf 1\{yc'\in T\}\ge1$ en $\{g\in T\}$, como en el lema B.4. Tras recorrer los bloques, el lado izquierdo es a lo sumo $\mathbb P(\mathcal A)$ bajo el banco uniforme, igual a $\pi_r(d)A_k(d-2r)$ por (B.1).

Para verlo, insertemos dos vértices nuevos en un emparejamiento uniforme de $d-1$ vértices. De las $d$ opciones equiprobables, una une los nuevos y las demás dividen una arista anterior en cualquiera de las dos orientaciones. Borrar los nuevos invierte la construcción. Se conserva la evitación de $t$ pares antiguos disjuntos y los nuevos éxitos dividen la única arista prohibida presente. Para $1\le t\le j-1$ resulta
$$
A_t(d)-A_t(d-2)=\frac{2t}{d(d-2)}A_{t-1}(d-4),\qquad
A_t(d-2)\ge\frac{d-3}{d-2}A_{t-1}(d-4).
$$
La segunda desigualdad se obtiene evitando $t-1$ pares y restando los casos que contienen el último par, por la misma monotonía con dos vértices menos. Así $A_t(d)\le(1+2t/(d(d-3)))A_t(d-2)$, también para $t=0$. En consecuencia,
$$
A_{t+1}(d)=A_t(d)-A_t(d-2)/d\le(1-a)A_t(d).
$$
Al iterar y usar la monotonía obtenemos $A_k(d-2r)\le A_k(d)\le q^k$. ∎

Para obtener (7) condicionamos en $P$ y las auxiliares. Las uniformes de rescate aportan $\lambda$ por disparador y los relojes privados sus factores afines. El lema B.5 acota la contribución del banco por $\pi_{|F|}(d)q^{|O|}$. Por el lema B.3(a) podemos promediar sobre $\xi'$ con su ley producto $w$. Cada compuerta es una variable de Bernoulli independiente de parámetro $3/4$. El factor de fila para un posible rescate es $x_e+\lambda z\,y_e$, donde $y_e=1-G_{h(e)}$ y $h(e)$ es el bloque cuya compuerta cerrada crea el disparador. Una compuerta aparece en dos factores a lo sumo. Sustituir $z^r$ por $\pi_r(d)$ y usar la cota reponderada de la sección 4.2 da $K_j^\ast(\lambda)$. La cota de norma y el promedio sobre inyecciones dan (7).

### B.4. Masa condicional exacta del banco

Para el teorema 4.2 conservamos el término descartado en la prueba del lema B.5. Sea $O_b$ el conjunto de requisitos ordinarios cuyo bloque contiene una arista de $P$, y sea $b=|O_b|$. Con la notación de (B.3),
$$
\begin{aligned}
&\mathbb P(F\subseteq T,\ O\cap T=\varnothing\mid P,\xi')\\
&\quad=\sum_{U\subseteq O_b}(-1)^{|U|}\pi_{r+2|U|}(d)
 A_{k-|U|}(d-2r-4|U|)\\
&\quad=\pi_r(d)A_{k,b}(d-2r), 
\end{aligned}\tag{B.4}
$$
donde $A_{k,b}(D)=\sum_\ell[z^\ell](1-z)^{k-b}(1-z-z^2)^b\pi_\ell(D)$.

En efecto, para $g=xc\in O_b$ escribamos $P_i=\{yc'\}$. En $\{g\in T\}$ el factor de densidad es exactamente $1+\mathbf 1\{yc'\in T\}$. El argumento de pares del lema B.5 da
$$
\mathbb E[W\kappa_i\mathbf 1\{g\notin T\}]
=\mathbb E[W\mathbf 1\{g\notin T\}]
-\mathbb E[W\mathbf 1\{g,yc'\in T\}].
$$
Elegir el segundo término para los requisitos de $U$ fuerza dos aristas adicionales del banco por elección. Los otros $k-|U|$ requisitos deben evitar el banco. La ecuación (B.1) da la primera suma de (B.4). Al desarrollar por inclusión y exclusión obtenemos el factor $1-z$ para un requisito ordinario en un bloque vacío y $1-z-z^2$ para uno en un bloque ocupado. Cuando $b=0$, (B.3) vale con igualdad.

### Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín su amor, paciencia y apoyo.

### Uso de inteligencia artificial y herramientas computacionales

Certo Math 0.40.0 [3] verificó las condiciones de signo de los cálculos de referencia. Certo Math 0.41.0 [3] verificó las desigualdades finitas de las dos últimas filas de la tabla 4. Lean 4 verificó las pruebas desde la ley de rescate hasta ambas cotas de probabilidad. Los programas adjuntos en Python usan aritmética racional para reproducir la figura 3 y comprobar la reserva de dos bloques. ChatGPT/Codex (OpenAI) y Claude (Anthropic) ayudaron a desarrollar y comprobar los argumentos, preparar los certificados, formalizar los resultados en Lean y preparar el manuscrito. ChatGPT/Codex también ayudó con los ejemplos ponderados, la traducción al español y la revisión editorial. El autor es responsable de los argumentos, las citas, el código y la presentación. Ningún sistema de IA figura como autor.

### Disponibilidad de datos y código

Las [fuentes de Lean y los enunciados de comparación](https://github.com/jtraverso/poisson-reserves-stability/tree/paper1-lean-r3-20261227) están disponibles bajo la etiqueta `paper1-lean-r3-20261227`. El complemento incluye el índice de declaraciones, el informe de axiomas, las fuentes de las figuras, los valores enteros usados en la proposición 7.4 y los programas para el teorema 4.2 y la sección 7. La prueba del teorema 4.2 es independiente del certificado en Python.

## Referencias

[1] J. Borcea, P. Brändén, and T. M. Liggett. Negative dependence and the geometry of polynomials. *Journal of the American Mathematical Society* **22**(2) (2009), 521–567. [DOI](https://doi.org/10.1090/S0894-0347-08-00618-8).

[2] P. Brändén and J. Huh. Lorentzian polynomials. *Annals of Mathematics* **192**(3) (2020), 821–891. [DOI](https://doi.org/10.4007/annals.2020.192.3.4).

[3] J. P. Traverso. *Certo Math*. PyPI, versions [0.40.0](https://pypi.org/project/certo-math/0.40.0/) and [0.41.0](https://pypi.org/project/certo-math/0.41.0/).

[4] C. Chekuri, J. Vondrák, and R. Zenklusen. Dependent randomized rounding via exchange properties of combinatorial structures. *Proceedings of FOCS 2010*, 575–584. [DOI](https://doi.org/10.1109/FOCS.2010.60).

[5] C. Chekuri, J. Vondrák, and R. Zenklusen. Submodular function maximization via the multilinear relaxation and contention resolution schemes. *SIAM Journal on Computing* **43**(6) (2014), 1831–1879. [DOI](https://doi.org/10.1137/110839655).

[6] R. Gandhi, S. Khuller, S. Parthasarathy, and A. Srinivasan. Dependent rounding and its applications to approximation algorithms. *Journal of the ACM* **53**(3) (2006), 324–360. [DOI](https://doi.org/10.1145/1147954.1147956).

[7] D. G. Harris. Dependent rounding with strong negative-correlation, and scheduling on unrelated machines to minimize completion time. *ACM Transactions on Algorithms* **22**(2) (2026), 1–24. Published online December 8, 2025. [DOI](https://doi.org/10.1145/3774415).

[8] O. J. Heilmann and E. H. Lieb. Theory of monomer-dimer systems. *Communications in Mathematical Physics* **25**(3) (1972), 190–232. [DOI](https://doi.org/10.1007/BF01877590).

[9] J. Kahn and P. M. Kayll. On the stochastic independence properties of hard-core distributions. *Combinatorica* **17**(3) (1997), 369–391. [DOI](https://doi.org/10.1007/BF01215919).

[10] T. M. Liggett. Ultra logconcave sequences and negative dependence. *Journal of Combinatorial Theory, Series A* **79**(2) (1997), 315–325. [DOI](https://doi.org/10.1006/jcta.1997.2790).

[11] The mathlib Community. The Lean mathematical library. *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 367–381. [DOI](https://doi.org/10.1145/3372885.3373824).

[12] T. S. Motzkin and E. G. Straus. Maxima for graphs and a new proof of a theorem of Turán. *Canadian Journal of Mathematics* **17** (1965), 533–540. [DOI](https://doi.org/10.4153/CJM-1965-053-6).

[13] L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. *Automated Deduction – CADE 28*, Lecture Notes in Computer Science **12699** (2021), 625–635. [DOI](https://doi.org/10.1007/978-3-030-79876-5_37).

[14] J. Naor, A. Srinivasan, and D. Wajc. Online dependent rounding schemes for bipartite matchings, with applications. *Proceedings of the 2025 Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, 3116–3154. [DOI](https://doi.org/10.1137/1.9781611978322.100).

[15] V. Nikiforov. An extension of Maclaurin's inequalities. [arXiv:math/0608199](https://arxiv.org/abs/math/0608199), revised 2013.

[16] P. Nuti and J. Vondrák. Towards an optimal contention resolution scheme for matchings. *Mathematical Programming* **210**(1–2) (2025), 761–792. [DOI](https://doi.org/10.1007/s10107-024-02178-w).

[17] A. Panconesi and A. Srinivasan. Randomized distributed edge coloring via an extension of the Chernoff–Hoeffding bounds. *SIAM Journal on Computing* **26**(2) (1997), 350–368. [DOI](https://doi.org/10.1137/S0097539793250767).

[18] R. Pemantle and Y. Peres. Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures. *Combinatorics, Probability and Computing* **23**(1) (2014), 140–160. [DOI](https://doi.org/10.1017/S0963548313000345).

[19] J. Pitman. Probabilistic bounds on the coefficients of polynomials with only real zeros. *Journal of Combinatorial Theory, Series A* **77**(2) (1997), 279–303. [DOI](https://doi.org/10.1006/jcta.1997.2747).

[20] T. Pollner, A. Saberi, and A. Wikum. Optimal rounding for two-stage bipartite matching. *Proceedings of the 2026 Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, 5886–5913. [DOI](https://doi.org/10.1137/1.9781611978971.209).

[21] J. P. Schmidt, A. Siegel, and A. Srinivasan. Chernoff–Hoeffding bounds for applications with limited independence. *SIAM Journal on Discrete Mathematics* **8**(2) (1995), 223–250. [DOI](https://doi.org/10.1137/S089548019223872X).

[22] J. P. Traverso Gianini. *Poisson bounds for marked matchings and the optimal retained mass*. Preprint 1.0, December 7, 2026; formal companion revised December 12, 2026. [DOI: 10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502).
