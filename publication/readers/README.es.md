# Dominación y enumeración en rejillas de bloques perforados

**Timur Bakhodirkhodzhaev** · [ORCID](https://orcid.org/0009-0009-0068-8582) · [DOI](https://doi.org/10.5281/zenodo.24794960)

[English](README.en.md) | [Русский](README.ru.md) | [日本語](README.ja.md) | [Español](README.es.md) | [简体中文](README.zh-Hans.md) | [繁體中文](README.zh-Hant.md)

Resumen, definiciones y enunciados de los teoremas. Las demostraciones están en el artículo completo.

## Resumen

Cada celda ocupada de una rejilla cuadrada finita se sustituye por un ciclo de ocho vértices; los bloques vecinos se unen mediante tres aristas. Sean $B$ el número de bloques y $\gamma,i$ los números de dominación ordinaria e independiente. Para rectángulos completos de $w$ por $h$, $w,h\ge3$, ambos números son $2wh+1$ si $|w-h|\le1$ y $2wh+2$ en caso contrario. Un criterio de camino escalonado caracteriza la igualdad $2B+1$ en marcos completos con exactamente una fuente y un sumidero en cada orientación diagonal. Una familia conexa de marcos completos de anchura fija 11 (sin la condición de unicidad) satisface $i-\gamma\ge\lceil n/2\rceil-2$ para todo $n\ge1$. Una recurrencia exacta por filas calcula ambos mínimos y el número de subconjuntos que los alcanzan para cualquier máscara finita.

Para rectángulos completos de $m$ por $m$ y de $m$ por $m+1$, $m\ge3$, los números de conjuntos dominantes independientes de cardinalidad mínima son $8m-12$ y $4m-4$, respectivamente. Los recuentos se estabilizan en varias franjas estrechas; a anchura cuatro, el recuento ordinario es al menos $2^{\lfloor(h-8)/3\rfloor}$ si $h\ge8$. Por separado, una franja perforada del grafo del rey de tres columnas y altura $3h$ tiene $\gamma=i=h+1$ y exactamente $\max(2,h)$ conjuntos mínimos en cada modo, $h\ge1$. Las demostraciones combinan argumentos estructurales y cálculos finitos exactos.

**Palabras clave:** número de dominación; dominación independiente; rejillas de bloques perforados; conjuntos dominantes de cardinalidad mínima; matrices de transferencia.

- [Índice de evidencia formal](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/publication/FORMAL-STATEMENT-INDEX.md)
- [v3](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3)

[Artículo íntegro actual en inglés](../unified/article.pdf) · [Demostraciones y certificados](../PUBLIC-CITATION-INDEX.md)

Definiciones: $B=|H|$ cuenta las celdas de la rejilla de bloques. Un marco completo contiene todo el borde del rectángulo con $w,h\ge3$; un rectángulo completo contiene todas sus celdas. Un conjunto de cardinalidad mínima tiene la menor cardinalidad entre todos los admisibles; no es meramente minimal por inclusión. La dominación ordinaria usa vecindades cerradas y no exige independencia; la independiente prohíbe vértices seleccionados adyacentes. Se cuentan subconjuntos distintos, no clases de simetría. En una orientación diagonal, una fuente carece de vecinos al oeste y al norte, y un sumidero al este y al sur; la otra orientación se obtiene por reflexión. La franja del grafo del rey usa adyacencia de Chebyshev, no de Manhattan, con tres columnas y el vértice central de la columna central eliminado en cada terna de filas. Una cota inferior no es un valor exacto. El artículo íntegro define las condiciones de apoyo del camino escalonado y las premisas finitas. Los símbolos $\gamma,i$ denotan los dos mínimos y $c_o,c_i$ los respectivos números de subconjuntos que los alcanzan. La franja del grafo del rey no tiene aristas de cierre periódico. Aquí $H$ es el conjunto finito de celdas ocupadas de la rejilla de bloques; un puerto es el punto medio de un lado del bloque de ocho vértices. Los números $s,t$ cuentan las fuentes y los sumideros; $s',t'$ los cuentan tras reflejar una coordenada. Un conjunto dominante ajustado tiene cardinalidad $2B+1$.

## Índice de teoremas

Los enunciados corresponden al original v3. Consúltense sus definiciones y notación; los enlaces a objetivos formales no implican que cada teorema completo constituya un único objetivo comparado.

### 1. Cotas de dominación

[Artículo en inglés, p. 6](../unified/article.pdf#page=6)


Para todo $H$ finito,


$$
2B\leq\gamma(G(H))\leq i(G(H))\leq 2B+\min(s+t,s'+t').
$$



### 2. Cotas para marcos completos

[Artículo en inglés, p. 6](../unified/article.pdf#page=6)


Para un marco completo, $\gamma\ge2B+1$. Si cada par de esquinas extremas opuestas contiene una esquina bloqueada (falta el bloque diagonal interior), entonces $\gamma\ge2B+2$. Bajo esta condición de esquinas bloqueadas, si $\min(s+t,s'+t')=2$, entonces $\gamma=i=2B+2$.


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionGeneral.lean#L21-L34), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionFrontier.lean#L17-L32), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionResidual.lean#L48-L66)

### 3. Criterio de escalera con extremos diagonales únicos

[Artículo en inglés, p. 7](../unified/article.pdf#page=7)


Supóngase que un marco completo tiene exactamente una fuente y un sumidero en cada orientación diagonal. Entonces $\gamma=i\in\{2B+1,2B+2\}$, y $\gamma=i=2B+1$ si y solo si es admisible al menos una de las 4 orientaciones normalizadas de escalera.


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMask.lean#L37-L52)

### 4. Dominación exacta de rectángulos

[Artículo en inglés, p. 9](../unified/article.pdf#page=9)


Para todos los rectángulos completos de bloques $w,h\ge3$,


$$
\gamma=i=\begin{cases}2wh+1,& |w-h|\leq 1,\\2wh+2,&\text{en otro caso}.\end{cases}
$$


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 5. Transferencia exacta por filas y recuento

[Artículo en inglés, p. 10](../unified/article.pdf#page=10)


Para toda máscara finita de bloques contenida en una caja de coordenadas no negativas de $w$ por $h$ con $w\ge0$, $h>0$, la transferencia ejecutable por filas devuelve un par (k,c), donde k es el mínimo exacto y c es el número de subconjuntos de vértices del grafo original que alcanzan el mínimo, en modo ordinario o independiente. No se requiere ninguna hipótesis de marco o conexidad. El mínimo devuelto se alcanza, no existe conjunto factible más pequeño, y el recuento devuelto es exactamente el número de conjuntos de cardinalidad mínima. Es un algoritmo exacto, no una expresión universal en forma cerrada ni una afirmación de tiempo polinómico para anchura variable.


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskTransfer.lean#L27-L52)

### 6. Brecha aditiva no acotada a anchura fija

[Artículo en inglés, p. 12](../unified/article.pdf#page=12)


Para cada $n\ge1$ existe una máscara conexa con marco completo $H_n$ de anchura en bloques $11$ tal que


$$
\gamma(G(H_n))\le116n+46,\qquad
i(G(H_n))\ge117n+44-\lfloor n/2\rfloor.
$$


Por consiguiente, $i(G(H_n))-\gamma(G(H_n))\ge\lceil n/2\rceil-2$.


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionConnectedFrame.lean#L9-L16)

### 7. Recuento independiente en rectángulos casi cuadrados

[Artículo en inglés, p. 14](../unified/article.pdf#page=14)


Para un rectángulo completo de $m$ por $m$, $m\ge3$, se tiene $c_i=8m-12$. Para $m$ por $(m+1)$, $m\ge3$, se tiene $c_i=4m-4$. Aquí $w,h$ son las dos dimensiones en bloques y la cardinalidad óptima es $2wh+1$ por el teorema 4.


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionCount.lean#L14-L21), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 8. Estabilización a anchura tres

[Artículo en inglés, p. 16](../unified/article.pdf#page=16)


Para un rectángulo completo de $3$ por $h$,

| Modo | Dominio | Mínimo | Número de conjuntos mínimos |
|---|---|---|---|
| Ordinario | $h\geq9$ | $6h+2$ | 7098 |
| Independiente | $h\geq6$ | $6h+2$ | 1152 |


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripE.lean#L24-L28)

### 9. Recuentos exactos estabilizados en franjas estrechas

[Artículo en inglés, p. 16](../unified/article.pdf#page=16)


Para las franjas completas de bloques, los siguientes recuentos estabilizados son exactos:

| Anchura | Modo | Dominio | Mínimo | Número de conjuntos mínimos |
|---|---|---|---|---|
| 1 | Ordinario | $h\geq4$ | $2h+2$ | 98 |
| 1 | Independiente | $h\geq4$ | $2h+2$ | 18 |
| 2 | Ordinario | $h\geq7$ | $4h+2$ | 992 |
| 2 | Independiente | $h\geq5$ | $4h+2$ | 128 |
| 4 | Independiente | $h\geq7$ | $8h+2$ | 4608 |


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG4.lean#L23-L26)

### 10. Crecimiento exponencial a anchura cuatro

[Artículo en inglés, p. 16](../unified/article.pdf#page=16)


Para un rectángulo completo de bloques de anchura 4 y todo $h\ge8$, el número de subconjuntos dominantes ordinarios de cardinalidad mínima es al menos $2^{\lfloor(h-8)/3\rfloor}$.


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48), [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19)

### 11. Mínimos y recuentos exactos en la franja periódica del rey

[Artículo en inglés, p. 17](../unified/article.pdf#page=17)


Para todo entero $h\ge1$,


$$
\gamma(K_h)=i(K_h)=h+1,\qquad c_o=c_i=\max(2,h),
$$


y todo conjunto dominante de cardinalidad mínima es independiente.


Objetivos formales: [Lean](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionKing.lean#L18-L29)

