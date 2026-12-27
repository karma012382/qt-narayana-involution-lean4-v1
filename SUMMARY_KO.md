# Exchange involutions for the q,t-Narayana polynomials

Kangsu Kim (KΛRMA Research)  
ORCID 0009-0003-3133-8151  
KARMA082@proton.me

폭 4와 5에서는 비교차 분할을 각각 오각형과 육각형의 서로 교차하지 않는 현들의 다중집합으로 옮긴다. 다각형을 반사하면 skip과 mingarc가 서로 바뀐다. Cainelli 등이 폭 3에서 푼 공개문제 4.1의 다음 두 경우다.

폭을 고정하면 높이에 관계없이 같은 유한 표로 두 통계를 교환할 수 있다. 부호 항의 짝을 정한 뒤 원래 분할에 처음 돌아오는 시점에서 읽는다. 일반 폭 균형식은 Macdonald 내적을 이용해 수기로 증명했다. 생성함수의 기약분모도 수기로 결정했다.

Lean 4.37.1에서 폭 4·5·6·7은 모든 허용 길이에 대해 무조건이며 공리 0개다. 폭 6은 열 좌표를 쓴다. 일반 폭 대합은 식 (4)를 가정하며, 식 (3)의 정수합이 0이 아님도 증명했다. 일반 폭에서는 알려진 대칭과 순위 짝짓기를 사용한다. qtBench 문제 4가 요구하는 모든 폭의 직접 구성은 미결이다. OpenAI가 문제 4에 낸 제안은 공개본을 찾지 못해 비교하지 않았다. 정수 검산은 폭 1부터 7까지, 초과 길이 0부터 4까지의 26,754개 분할을 다룬다.

## Abstract

For the q,t-Narayana polynomials we give involutions that exchange area and bounce inside each fixed rectangle. At widths four and five the construction is direct: noncrossing partitions become multisets of noncrossing chords of a pentagon and of a hexagon, and a reflection of the polygon exchanges the two statistics. These are the next two cases of Open Problem 4.1 of Cainelli et al. [1], who settled width three. For every width k one finite table, depending only on k, gives an exchanging involution at all heights; the table pairs terms of equal rank, and its existence for general k is deduced from the known q,t-symmetry [4,5]. We also determine the reduced denominator of the generating series in the excess length. Lean proves the exchange at widths four through seven without assumptions and reduces general exchange to a finite balance identity. A direct construction for every width, as asked in qtBench Problem 4 [2], remains open.

Table 2 of [2] records a proposal by OpenAI for Problem 4, without code and still under assessment by the authors of [2]. No public copy was available on 27 December 2026.

## AI use

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
