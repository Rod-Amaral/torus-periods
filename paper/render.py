"""Typeset the proof. Run with Python 3 and ReportLab on Windows."""
import os, re, html
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph

root = Path(__file__).resolve().parents[1]
out = root/'output/pdf/Torus-periods.pdf'
out.parent.mkdir(exist_ok=True, parents=True)
fonts = Path(os.environ.get("WINDIR","C:/Windows"))/'Fonts'
for k, path in [('Body','cambria.ttc'),('Bold','cambriab.ttf'),('It','cambriai.ttf'),
                ('BI','cambriaz.ttf'),('Sans','calibri.ttf'),('SansB','calibrib.ttf'),
                ('Math','cambria.ttc')]:
    pdfmetrics.registerFont(TTFont(k, str(fonts/path), subfontIndex=int(k=='Math')))
pdfmetrics.registerFontFamily('Body',normal='Body',bold='Bold',italic='It',boldItalic='BI')
W,H=595,842
X,wide=53,489
ink,sea,soft,gray,line,pale = map(HexColor,['#16293C','#07675F','#415566','#506575','#BFCFD0','#ECF5F2'])
c=Canvas(str(out),pagesize=(W,H),invariant=1)
c.setTitle('Least periods for the toroidal no-three-in-line problem')
c.setAuthor('GPT 6.3 Astra (OpenAI Codex)')
c.setCreator('GPT 6.3 Astra (OpenAI Codex)')
c.setSubject('AI-generated proof by GPT 6.3 Astra in Lean 4. Rodrigo Amaral is the publisher only. Version 1.6.0.')
def text(x,y,s,font='Sans',size=10,col=ink,align='left'):
    c.setFillColor(col)
    c.setFont(font,size)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,y,s)
def rule(x1,y,x2,color=line,sw=.6):
    c.setLineWidth(sw); c.setStrokeColor(color); c.line(x1,y,x2,y)
def math(s):
    # Mark individual scalar variables in italics. Braced exponents and indices.
    s=s.replace('-', '−')
    parts=re.split(r'([A-Za-z]+|[ℤℕℱ∣∤∏∥⌈⌉≤≥≠∈∩⊂∤⇒⇔∑→−∞≡∤∥∃∀∤↦∪∅⌊⌋∉ℓ])',s)
    s=''.join('<i>'+w+'</i>' if w in ('qp','rs','hp','cd','hM') or (len(w)==1 and w.isascii() and w.isalpha())
              else '<font name="Math">'+w+'</font>' if len(w)==1 and w and w in 'ℤℕℱ∣∤∏∥⌈⌉≤≥≠∈∩⊂∤⇒⇔∑→−∞≡∤∥∃∀∤↦∪∅⌊⌋∉ℓ'
              else html.escape(w) for w in parts)
    while re.search(r'[\^_]\{[^{}]*\}',s):
        s=re.sub(r'\^\{([^{}]*)\}',r'<super>\1</super>',s)
        s=re.sub(r'_\{([^{}]*)\}',r'<sub>\1</sub>',s)
    return s
def fmt(s):
    r=''.join(math(t) if i%2 else html.escape(t) for i,t in enumerate(s.split('$')))
    return re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',r)
def para(s,sz=11.8,ld=16.95,gap=9,center=False,offset=0,width=None,color=ink):
    global y
    st=ParagraphStyle('proof',fontName='Body',fontSize=sz,leading=ld,textColor=color,alignment=1 if center else 0,
                      splitLongWords=False,allowWidows=0)
    p=Paragraph(fmt(s),st)
    w=width or wide-offset
    _,h=p.wrap(w,800)
    y-=h
    p.drawOn(c,X+offset,y)
    y-=gap
def eq(s,sz=13.0,gap=9):
    para('$'+s+'$',sz,sz*1.52,gap,True,color=sea)
def sub(s):
    global y
    y-=19
    text(X,y,s,'SansB',14,sea)
    y-=9
def page(num,head,name=None):
    global y
    c.bookmarkPage('p'+str(num))
    c.addOutlineEntry(name or head,'p'+str(num))
    text(X,797,'DISCRETE GEOMETRY     /     v1.6.0','SansB',9.4,sea)
    text(W-X,797,head.upper(),'SansB',9.4,gray,'right')
    rule(X,787,W-X)
    rule(X,51,W-X)
    text(X,34,'AI-generated proof   /   Publisher Rodrigo Amaral   /   github.com/Rod-Amaral/torus-periods','Sans',9.5,gray)
    c.linkURL('https://github.com/Rod-Amaral/torus-periods',(X,30,X+342,44),relative=0)
    text(W-X-64,34,'CC BY 4.0','SansB',9.5,sea,'right')
    c.linkURL('https://creativecommons.org/licenses/by/4.0/',(W-X-112,30,W-X-64,44),relative=0)
    text(W-X,34,f'{num}   /   41','SansB',10,sea,'right')
    y=765
    if name:
        text(X,y-13,name,'Bold',22)
        y-=32
def done():
    print('page',c.getPageNumber(),'bottom',round(y,1))
    c.showPage()
def block(title,lines):
    global y
    h=35+len(lines)*23
    c.setFillColor(pale)
    c.roundRect(X,y-h,wide,h,5,fill=1,stroke=0)
    text(X+14,y-19,title,'SansB',10,sea)
    y-=27
    for s in lines: eq(s,13,3.24)
    y-=19
page(1,'AI-generated proof    /    Not peer reviewed')
text(X,741,'Least periods for the toroidal','Bold',27)
text(X,709,'no-three-in-line problem','Bold',27)
text(X,685,'GPT 6.3 Astra','SansB',12,sea)
text(X+81,685,'AI author (OpenAI Codex)     /     Rodrigo Amaral is the publisher only','Sans',10,soft)
y=666
para('How many points can one place on a grid with wraparound edges if no line may contain three? For each fixed width $m>1$, the answer repeats as the height grows. We prove $m^{2} ∣ 2M$ for every period $M$ and determine the least period for several families of widths.',12.2,17.4)
para('Let $τ(m,n)$ be the maximum on $T(m,n) = (ℤ/mℤ) × (ℤ/nℤ)$. A line is the image of an integer lattice line. Equivalently, three points must never lie in one translate of a cyclic subgroup. A set satisfying this condition is called a cap.')
para('For $m ≥ 2$, write $p^{a} ∥ m$ when $p$ is prime and $a ≥ 1$ is its exact exponent. Put $c(p,a) = 2a-2$ for $p=2$ and $c(p,a) = 3a-2$ otherwise. Define')
eq('B(p) = c(p,a) + ⌈log_{p}(2m/p^{a})⌉,         P(m) = ∏_{p^{a} ∥ m} p^{B(p)}.')
block('THEOREM 1     /     VERIFIED IN LEAN 4     /     ALL HEIGHTS  n ≥ 1',[
    'τ(m,n) = τ(m, gcd(n,P(m))),',
    'τ(m,n + P(m)) = τ(m,n),        τ(m,P(m)) = 2m.'])
para('Skotnica [1] proved periodicity. Henriksson’s unrefereed, AI-generated preprint [4] gives the digit construction and finite test. Page 9 uses exhaustive counting. Pages 32 to 41 give further results. A simple rule for all widths remains open.')
sub('An eight-point example')
y-=25
base=y
for i in range(4):
    text(X+10,base-i*19-3,str(i),'Sans',9,gray,'center')
    for j in range(8):
        x0=X+30+j*21
        if not i: text(x0,base+12,str(j),'Sans',9,gray,'center')
        hot=j in (0,1) if i%2==0 else j in (6,7)
        c.setFillColor(sea if hot else line)
        c.circle(x0,base-i*19,4.4 if hot else 1.65,fill=1,stroke=0)
y=base+10
para('At width $4$, the formula gives $P(4)=8$. The construction places two points in each row. Even rows use columns 0 and 1, odd rows use 6 and 7. A third point in any row would already form a line.',11.1,15.4,offset=221)
y=min(y,base-78)
para('**Main results.** Pages 2 to 13 give the finite characterization and binary minimality. Pages 14 to 24 treat odd prime powers and classify all prime cubes. Pages 25 to 31 cover mixed widths, every width twice a prime and growth at prime powers.',10.9,15.2,color=soft)
para('**The exception at five.** For odd primes $p$, the least period at width $p^{3}$ is $p^{7}$ except at $p=5$. The least period at width 125 is 390,625. Lean proves that 78,125 fails.',10.9,15.2,color=soft)
done()

page(2,'Construction','1   A product construction')
para('Fix positive integers $r,s$ and a prime $p ∤ rs$. Write $t = τ^{*}(r,s) = max(2, τ(r,s))$. The star changes only the one-point torus. It lets us use a list of labels, with no three distinct indices giving entries on one line. A repeated entry and any third entry lie on a line, so a list of length at least three has no repetitions. Each fixed first coordinate is a line, hence $t ≤ 2r$. Let $D=⌈log_{p} t⌉$.')
block('PRODUCT LEMMA     /     a ≥ 1   AND   b ≥ 0',[
    'τ(r p^{a}, s p^{b}) ≤ p^{a} t,',
    'τ(r p^{a}, s p^{b}) = p^{a} t     if     b ≥ D + c(p,a).'])
sub('Separate the coprime factors')
para('By the Chinese remainder theorem the new torus is the product of $T(p^{a},p^{b})$ and $T(r,s)$. Three points lie on a line precisely when this holds in both projections. Indeed, the product of two cyclic subgroups of coprime orders is cyclic. In the other direction, the image of a cyclic subgroup is cyclic. This argument allows repeated projected points.')
para('The line conventions agree. For a nonzero direction in the finite group, lift it to a pair of integers. Dividing by their greatest common divisor produces a primitive direction whose projected line contains the original cyclic coset. A trivial coset lies on any line through its point.')
para('Fix a first coordinate in the prime-power factor. Every triple in that slice lies on a line locally, so its projections to $T(r,s)$ must form an admissible list. The $p^{a}$ slices each contain at most $t$ points. This proves the upper bound.')
sub('Encode the points in each slice')
para('Following Henriksson [4, equations (5) and (7)], choose a maximum list $Q_{0}, …, Q_{t-1}$. For $0 ≤ x < p^{a}$, write $x = ∑_{j=0}^{a-1} d_{j} p^{j}$ with digits in $[0,p-1]$. Let $ℓ=2$ when $p=2$ and $ℓ=3$ otherwise. Use the least nonnegative remainder in the map')
eq('g(d) = (d^{2} mod p) + p d,        f(x) = ∑_{j=0}^{a-1} g(d_{j}) p^{ℓ j}.')
para('For each $x$ and each label $0 ≤ z < t$, use the following point in the product, reducing the second coordinate modulo $p^{b}$.')
eq('((x, z + p^{D} f(x)), Q_{z}).')
para('At two our digit is $3d$ in place of $d$. When $p=2$ and $a=1$ the bound saves one digit. The first coordinate and the low $D$ digits identify the point. Three distinct labels rule out a line in the base torus. Page 3 treats the other triples.')
done()


page(3,'Proof of the product lemma','2   Why no triple lies on a line')
para('For an integer $w ≠ 0$, let $v_{p}(w)$ be its exponent of divisibility by $p$. Set $v_{p}(0)=∞$. In the local torus call the two coordinates $x,y$. The digit map has a useful property. When two $x$ values agree in their first $k$ low digits, the corresponding $f$ values agree modulo $p^{ℓ k}$.')
sub('A necessary determinant test')
para('Subtract one point $A$ from the other two. Suppose the first differences are divisible by $p^{j}$ and the second differences by $p^{h}$, with $0 ≤ j < a$ and $0 ≤ h < b$. Divide the respective coordinates by these powers. Collinearity forces the determinant of the resulting two vectors to vanish modulo')
eq('p^{min(a-j, b-h)}.')
para('To see this, intersect the cyclic subgroup containing the two differences with the subgroup of pairs divisible by the indicated powers. The intersection is cyclic. Division maps this subgroup of divisible pairs isomorphically to $T(p^{a-j},p^{b-h})$. Reducing both coordinates to the smaller modulus makes both vectors scalar multiples of one generator. Their determinant vanishes there.')
sub('Exactly two labels agree')
para('Let $A,B$ have one label and $C$ another. Put $k=v_{p}(x_{B}-x_{A}) < a$ and $h=v_{p}(z_{C}-z_{A}) < D$. The second difference from $A$ to $C$ has order $h$, whereas the one from $A$ to $B$ has order at least $D+ℓ k$. Divide the second coordinates by $p^{h}$, leaving the first coordinates unchanged.')
para('The two determinant terms have orders $k$ and at least $1+ℓ k$. The determinant therefore has order $k$. But $b-h ≥ c(p,a)+1 ≥ a$, so the test requires order at least $a$.')
sub('All three labels agree')
para('The three $x$ values are distinct. Let $j$ be the first digit position, starting at zero, at which they disagree. If all three digits differ, $p$ is odd. Divide the differences by $(p^{j}, p^{D+3j})$. At least one digit remains in each coordinate. Modulo $p$ the points, up to translation, are $(d,d^{2})$ for three distinct digits $d$. Their determinant is a product of three nonzero differences.')
para('Otherwise $A,B$ agree at position $j$ and $C$ differs. Put $k=v_{p}(x_{B}-x_{A})>j$, so $j ≤ a-2$. The difference of the two distinct digit codes has order $e ≤ 1$ since $g$ separates digits modulo $p^{2}$. For $p=2$ we have $e=0$. Thus $h=v_{p}(y_{C}-y_{A})=D+ℓ j+e$ while $v_{p}(y_{B}-y_{A}) ≥ D+ℓ k$.')
para('After division by $(p^{j},p^{h})$, the first term has order $k-j$, the other at least $ℓ(k-j)-e > k-j$. Yet $b-h ≥ c(p,a)-ℓ j-e ≥ a-j$, using $j ≤ a-2$. The determinant test again gives a contradiction. This completes the product lemma.')
done()

page(4,'Proof of Theorem 1','3   From prime powers to all heights')
sub('Reducing the height')
para('A prime power in $n$ whose prime does not divide $m$ may be removed in full. It contributes a cyclic factor of order coprime to the remaining torus. Every triple is collinear in that factor, hence it imposes no restriction. Passing to lists as on page 2 also covers repeated projections.')
para('For $p^{a} ∥ m$ write $m = r p^{a}$ and $n = s p^{b}$ with $p ∤ rs$. The threshold $B(p)$ uses $2r$, an upper bound on $τ^{*}(r,s)$. Once $b ≥ B(p)$, the product lemma gives')
eq('τ(m,n) = p^{a} τ^{*}(r,s) = τ(m, s p^{B(p)}).')
para('Lowering each exponent in turn leaves exactly $gcd(n,P(m))$. Adding $P(m)$ to the height preserves that gcd. This establishes both the reduction and periodicity.')
sub('Attaining two points per row')
para('Now take $n$ divisible by $P(m)$. Remove one prime at a time from both coordinates using the product lemma. Removing a factor of the width only decreases the thresholds at the remaining primes. Every step therefore gives equality. The extracted factors multiply to $m$ and the remaining torus has width one, with list maximum two. Thus $τ(m,n)=2m$.')
para('Reversing the steps constructs a cap. Start with two copies of the point in $T(1,1)$. Each step replaces a label by one point per new local row. Use the Chinese remainder theorem to recover the global coordinates. The first step already produces distinct points.')
sub('Determining the least period by finite search')
para('For each divisor $d$ of $P=P(m)$, enumerate subsets on $T(m,d)$ to find $F(d)=τ(m,d)$. For any divisor $M$ of $P$, test the following finite condition.')
eq('F(d) = F(gcd(d,M))        for every divisor d of P.')
para('If it holds, the gcd formula gives $τ(m,n)=F(gcd(n,M))$ for every $n$, hence $M$ is a period. Conversely, suppose $M$ is a period. Put $g=gcd(d,M)$. By the generalized Chinese remainder theorem a positive multiple $u$ of $d$ exists with $u ≡ g$ modulo $M$, since the two residues agree modulo $g$.')
para('The cap number cannot decrease when the height is multiplied. A line in the larger torus would project to one in the smaller torus. Thus $τ(m,g) ≤ τ(m,d) ≤ τ(m,u) = τ(m,g)$. This proves necessity. The least positive period divides every period by the division algorithm, so it is the smallest passing divisor.')
para('**Verification.** Lean checks the finite criterion and minimality in TorusLeast. The proof does not require the table to be injective. Computing the table by enumeration can still be expensive.',10.7,14.4,color=soft)
done()

page(5,'Theorem 2   /   Verified in Lean 4','4   Least periods for products of two primes')
para('**Theorem 2.** Let $q < p$ be primes. Assume either $q=2$ and $p ≥ 29$, or $q$ is odd and $p > 8q^{3}$. Put $K=⌈log_{q}(p+1)⌉ + c(q,1)$. The least period for width $qp$ is $M=q^{K}p^{2}$. We first prove the exact transition')
eq('τ(qp, q^{k}p) = q(p+1)    ⇔    k ≥ K,        k ≥ 0.')
para('An arc in the affine plane over a field of odd prime order $p$ has at most $p+1$ points. Indeed, the $p+1$ directions through a point give at most $p+2$. Equality would pair up an odd number of points in each fixed direction. A conic $x^{2}-d y^{2}=1$ for nonsquare $d$ attains $p+1$, by taking the second intersection along each line through $(1,0)$ and counting the tangent once. Call a maximum arc an oval. The product lemma gives the upper bound $q(p+1)$ and equality for $k ≥ K$.')
para('The exclusion of equality when $q=2$, $k=1$ and $p ≥ 7$ was proved by Stępień [3, Theorem 2.4]. The argument below concerns the full transition as $k$ varies in our stated range.',10.7,14.4,color=soft)
sub('An arc in a union of conics')
para('Let $Δ=4$ for $q=2$ and $Δ=4q(q-1)$ otherwise. Put $t=1+Δ$ and $T=p+2-t$. We have $2q ≤ t < p$ and $T > 2q(t+1)$. In the binary case $T ≥ 26 > 24$. For odd $q$, the difference is $p+1-8q^{3}+4q^{2}>0$.')
para('**Claim.** An arc of size at least $T$ in a union of at most $q$ ovals lies on one of them. The appendix proves that an arc of size $p+2-d$ outside an oval, meaning that at least one of its points is outside, shares at most $2d+2$ points with that oval. Here $d ≤ t$. If no oval contains the arc, the union therefore accounts for at most $2q(t+1)<T$ points.')
para('In particular two different ovals have at most four points in common. Pages 7 and 8 give the elementary proof used in Lean. For broader results on planar arcs, see [2].')
sub('The rows at equality')
para('Suppose a cap reaches $q(p+1)$. Write the torus as $T(q,q^{k}) × T(p,p)$ and use $(x,y)$ for the first factor. Above a cyclic coset in that factor, projections to the plane form an arc, with no repetitions for three or more points. Hence every row of fixed $x$ gives a full conic $A_{x}$.')
para('Suppose the conics are not all identical. Discard in each row the points on any different row conic. At most $4(q-1)$ are lost per row. More than $p+1$ points remain, so their $y$ values cannot all be equal. Let $j$ be their first differing low digit, $u$ their common residue modulo $q^{j}$ and $d=(y-u)/q^{j} mod q$. For each nonzero $c$ modulo $q$, partition by $ε=x-cd mod q$. Each part lies over the cyclic coset through $(ε,u)$ in direction $(c,q^{j})$.')
done()


page(6,'Proof of Theorem 2','5   Counting the labels')
para('For $q=2$ both rows retain the same number $r ≥ p-3=T$. The larger part has at least $r$ points. By the claim it lies on one original conic, so it is exactly one retained row. Both $ε$ and $x$ switch with the row, forcing $d$ to be constant.')
para('For odd $q$, each part has at most $p+1$ points and the total deficit is at most $4q(q-1)$. Each has at least $T$ points, so each uses a single original conic. Points on different conics cannot have different digits. Choosing $c$ equal to the difference of their rows divided by the difference of their digits would put them in the same part. Comparing with a point on another conic gives the same conclusion within each conic. Again $d$ is constant, a contradiction.')
sub('The common conic')
para('Each of its $p+1$ points is a label, used once per row. A local cyclic coset through two copies of one label cannot contain any third occurrence, since a repeated label makes the projected triple collinear. All local positions are distinct. A coincidence would violate this rule using another copy of one label in a different row. For $q=2$ counting positions per row gives $2^{k} ≥ p+1$.')
para('For odd $q$ we prove by induction that any family obeying this rule has at most $q^{k-1}$ labels for $k ≥ 1$. At $k=0$ the group is cyclic and even one label is impossible. At $k=1$ two labels would form a $2q$-point arc, since every triple repeats a label. This exceeds $q+1$.')
para('For $k ≥ 2$ suppose a label varies in $y mod q$. Each copy has a partner with a different residue. Their difference generates a subgroup of order $q^{k}$, so their coset is the full inverse image of the line through their two cells $(x,y mod q)$. Each occupied cell of this label is exclusive. No constant-residue label can exist since its cells cross that line. Thus every label uses $q$ exclusive cells among $q^{2}$, giving at most $q ≤ q^{k-1}$ labels.')
para('Otherwise group labels by their residue $v$. Replacing $y$ by $(y-v)/q$ preserves the rule within each group since the reverse map sends cosets to cosets. Induction gives at most $q^{k-2}$ labels per group. Thus $p+1 ≤ q^{k-1}$, proving the transition.')
sub('Minimality')
para('Strip unrelated primes and write the height as $q^{k}p^{b}$. For $b=0$ the answer is $τ(q,q^{k})$. For $b ≥ 2$ it is $p$ times that number by the product lemma, since $2q < p$. Both stabilize by $k=2$. With the transition for $b=1$, this makes $M$ a period. But $M/p$ fails by comparing $M/p$ with $M$. Also choose $1 ≤ h < q$ with $hp ≡ -1 mod q$. Adding $hM/q$ to $q^{K-1}p$ raises the exponent of $q$ and leaves that of $p$ at one, changing the answer. Thus $M/q$ fails too. The least period divides $M$, so it equals $M$.')
rule(X,124,W-X)
text(X,109,'REFERENCES     /     CLICK TO OPEN','SansB',9,sea)
refs=[
    ('[1]  M. Skotnica, No-three-in-line problem on a torus: Periodicity. Discrete Mathematics 342 (2019), 111611.', 'https://arxiv.org/abs/1901.09012'),
    ('[2]  S. Ball and M. Lavrauw, Planar arcs. Theorem 1, page 2. arXiv:1705.10940.', 'https://arxiv.org/pdf/1705.10940#page=2'),
    ('[3]  Z. Stępień, Ovals in (Z/2pZ)². Annals of Combinatorics 24 (2020), 549-555.', 'https://doi.org/10.1007/s00026-020-00503-6')]
for i,(ref,url) in enumerate(refs):
    yy=94-i*14
    text(X,yy,ref,'Sans',9.45,soft)
    c.linkURL(url,(X,yy-2,W-X,yy+9),relative=0)
done()

page(7,'Appendix   /   Finite geometry','A   Tangents and coordinates on an oval')
para('**Intersection lemma.** Let $A$ be an oval in the affine plane over a field of odd prime order $p$. Let $B$ be an arc with at least three points and size $p+2-d$. If some point of $B$ is outside $A$, then')
eq('|A ∩ B| ≤ 2d+2.')
para('We prove the lemma from the tangent identity of Segre and interpolation. The Lean proof also derives the tangent identity and the coordinates used below.')
sub('Normalizing the tangent products')
para('For any arc $S$ of size $p+2-d$ and any $x ∈ S$, there are exactly $d$ directions through $x$ containing no other point of $S$. Multiply the affine equations of these tangents. The product can be scaled to a function $F_{x}$ such that, for distinct $x,y$ in the arc,')
eq('F_{x}(y) = 1 / ∏_{z ∈ S, z ≠ x,y} det(z-x, y-x).')
para('Indeed, write $y-x=(a,b)$. Use the equations $b-ma$ for finite slopes $m$ and $-a$ for the vertical direction. Multiply their evaluations over all directions except that of $y-x$. If $a ≠ 0$, the finite factors run over all nonzero field elements, with product $-1$. Including the vertical factor gives $a$. If $a=0$, the product is $b^{p}=b$. Write $c_{xy}$ for the result.')
para('Each remaining secant equation at $y$, multiplied by $c_{xz}$, equals the determinant in the display. Thus the product of the tangent equations divided by the product of $c_{xz}$ over all $z ≠ x$ in $S$ gives the stated normalization. Interchanging $x,y$ reverses each determinant. In particular')
eq('F_{x}(y) = (-1)^{d+1} F_{y}(x) ≠ 0.')
sub('Choosing the point at infinity')
para('Apply this to $A$ with $d=1$, so the forms are symmetric. Choose $O$ on $A$ outside $B$, possible by cardinality. Set $W=F_{O}$ and take $X$ to be an equation of a secant through $O$. The affine forms $W,X,1$ are independent. Symmetry gives $F_{x}(O)=W(x)$, so write')
eq('F_{x} = a_{x} W + b_{x} X + W(x).')
para('Evaluate symmetry at two fixed points of $A$ off $O$. Their ratios $X/W$ differ, since the points and $O$ are noncollinear. Solving this two-by-two system makes $a_{x}-1$ and $b_{x}$ linear in $W(x),X(x)$. Hence $F_{x}(x)=0$ gives $(α W+β X+2)W+γ X^{2}=0$ on $A$. If $γ=0$, an affine form equal to 2 at $O$ vanishes at three noncollinear points, impossible.')
done()

page(8,'Appendix   /   Finite geometry','B   The interpolation obstruction')
para('Put $Y=-(α W+β X+2)/γ$. Then $W,X,Y$ span the affine forms. On $A$ off $O$ their values are $w(1,t,t^{2})$ with $w=W(x) ≠ 0$ and $t=X(x)/w$. The $p$ distinct parameters exhaust the field. Thus $X^{2}=WY$ characterizes $A$. When $W=0$ it forces $X=0$, giving $O$. Otherwise the parameter determines the point since the forms span the constant function and both coordinates.')
sub('Removing the known root')
para('Assume $|A ∩ B|>2d+2$. Now use the tangents of $B$. At a common point with parameter $t$, each tangent has the form $b(X-tW)+c(Y-tX)$. Replace each such factor by $b+c u$ in $F_{x}$ and divide by $w^{d}$ to obtain $Q_{t}(u)$ of degree at most $d$. For another common point with parameter $u$ and weight $w_{u}$ this gives')
eq('F_{x}(y) = w^{d} w_{u}^{d} (u-t)^{d} Q_{t}(u),        Q_{t}(u) = -Q_{u}(t).')
para('Interpolate the first variable at $d+1$ common parameters to get $H(t,u)$ of degree at most $d$ in each variable, matching those rows. For each of the at least $d+2$ remaining parameters $u$, the identity $H(t,u)=-Q_{u}(t)$ holds at all nodes and hence everywhere. For each common $t$, it follows that $H(t,u)=Q_{t}(u)$ at all remaining $u ≠ t$, hence everywhere. Interpolating again gives $H(t,u)=-H(u,t)$ identically.')
sub('Projecting from an outside point')
para('Take $z$ in $B$ outside $A$, with coordinates $(r,s,h)=(W,X,Y)(z)$. Put $D=s^{2}-rh ≠ 0$, $U=s-rt$, $V=h-st$ and $j(t)=V/U$. Let $R(t)$ be $(-1)^{d+1}F_{z}$ evaluated at $(1,t,t^{2})$ using homogeneous linear factors. For each common $t$ with $U ≠ 0$, tangent symmetry gives')
eq('R(t) = U^{d} H(t,j(t)) ≠ 0.')
para('Both sides are polynomials of degree at most $2d$ after clearing the displayed denominator. At most one sample is lost, so the equality holds identically. For any remaining sample, $j(j(t))=t$ and $U(j(t))=D/U(t)$. Skew symmetry therefore gives $R(j(t))=-(D/U^{2})^{d} R(t)$.')
para('Yet every factor $a+b t+c t^{2}$ of the tangent product at $z$ satisfies $a r+b s+c h=0$. Expanding gives $a U^{2}+b U V+c V^{2}=D(a+b t+c t^{2})$. Multiplication gives the opposite sign, impossible since the field has odd characteristic and the value is nonzero. This proves the intersection lemma and completes Theorem 2.')
sub('Formal verification')
para('The Lean theorem Torus.overlap proves the intersection lemma. Torus.exact_set_period proves the least period for the two-prime family. The general formula on the following pages also specializes to this value by uniqueness of the least period.',10.8,15.1,color=soft)
done()
page(9,'Theorem 3   /   Finite characterization','6   A finite test for the least period')
para('Fix $m>1$. Write $[A]$ for 1 when the statement $A$ holds and 0 otherwise. Let $ℓ_{p}(k)$ be the least nonnegative integer $j$ with $p^{j} ≥ k$. For each $p^{a} ∥ m$ put $r=m/p^{a}$ and use the cost $c=c(p,a)$ from page 1. Set $P(1)=1$ and define')
eq('F_{p}=2a-[p=2],         B_{p}=c+ℓ_{p}(2r).')
para('The exponent of $p$ starts at $F_{p}$. Add one for each level $b$ below $B_{p}$ where some attainable list size on the smaller width fails to grow by the factor $p^{a}$. The integer $C$ below detects attainability. With $s$ running over positive divisors of $P(r)$, put')
eq('D_{p,b} = ∑_{s ∣ P(r)} ∑_{k=0}^{2r} [b<c+ℓ_{p}(k)] [C(r,s,k)>0] [C(m,sp^{b},p^{a}k)≤0].',12.15)
block('THEOREM 3     /     EVERY POSITIVE PERIOD IS A MULTIPLE OF L(m)',[
    'E_{p}=F_{p}+∑_{b=F_{p}}^{B_{p}-1} [D_{p,b}>0],        L(m)=∏_{p^{a} ∥ m} p^{E_{p}}.',
    'L(m) is the least period.       m^{2} / gcd(m,2) ∣ L(m) ∣ P(m).'])
sub('The integer sum')
para('For $u,v ≥ 1$ and $k ≥ 0$, let $h=lcm(u,v)$. Form a list $R$ of integer rows of length $k$. Take every $0 ≤ i<j<t<k$ and $0 ≤ α,β<h$ with $gcd(α,β,h)=1$. For each such choice include this row, using $e_{i}$ for the coordinate rows.')
eq('α(e_{t}-e_{i}) - β(e_{j}-e_{i}).')
para('For a subset $S$ of the row positions, stack the chosen rows above $d$ times the identity matrix of size $k$. Let $Δ_{d}(S)$ be the greatest common divisor of the absolute determinants formed by choosing $k$ rows of this matrix. In dimension zero the determinant is 1. Define')
eq('C(u,v,k) = ∑_{S ⊆ R} (-1)^{|S|} Δ_{u}(S) Δ_{v}(S).')
para('The Lean definition detFormula tests the attainable sizes on auxiliary grids by exhaustive counting. Even $C(6,6,6)$ has $2^{480}$ terms. Pages 10 to 12 prove the count, the exponent test and the lower bound. Page 13 gives examples where geometric arguments bypass the sums.')
para('**Width one.** At height one there is just one point. At every greater height the entire torus is cyclic, so the maximum is two. No positive shift preserves the first term.',10.9,15.2,color=soft)
done()

page(10,'Counting by determinants','7   From lines to modular equations')
para('We show that $C(u,v,k)$ counts admissible ordered lists of length $k$ on the torus. This uses the convention from page 2. A list of length two can repeat an entry. A list of length at least three cannot repeat an entry without producing a collinear triple.')
sub('One relation for both coordinates')
para('Write $h=lcm(u,v)$. Three points $A,B,E$ are collinear precisely when there are $α,β$ modulo $h$ with $gcd(α,β,h)=1$ satisfying')
eq('α(E-A)=β(B-A).')
para('Indeed, on a cyclic coset we have $B-A=iV$ and $E-A=jV$. Extract the common gcd of $i,j$ into $V$, then reduce the coprime multipliers modulo $h$. If both are zero, use $(1,0)$ and the zero direction. Conversely choose $xα+yβ ≡ 1$ modulo $h$. Then $V=x(B-A)+y(E-A)$ satisfies $αV=B-A$ and $βV=E-A$, as required.')
para('A triple is therefore forbidden exactly when a listed row vanishes on the vector of first coordinates modulo $u$ and on the vector of second coordinates modulo $v$. Imposing a selection of rows leaves independent systems on these two vectors.')
sub('Counting solutions over a composite modulus')
para('We claim that $Δ_{d}(S)$ equals the number of solutions of $Sz ≡ 0$ modulo $d$. Adjoin the rows of $dI$ and take a Bézout combination $(g,w)$ whose first entry is the positive gcd of the augmented first column. Retain the pivot and clear every old first entry by subtracting an integer multiple of it. The integral row span stays the same.')
para('After clearing, the first coordinate row of $dI$ leaves the tail $-(d/g)w$. Thus each solution $z$ of the tail system satisfies $g ∣ wz$. The omitted variable $x$ must satisfy $gx+wz ≡ 0$ modulo $d$. This gives exactly $g$ choices for $x$, since $g ∣ d$.')
para('The determinant gcd obeys the same recursion. By multilinearity any common divisor of the maximal minors remains a divisor when each row is an integer combination of the old rows. Apply this in both directions. In the cleared matrix every nonzero maximal minor uses the pivot once. Expanding along the first column gives $g$ times a tail minor up to sign, and every tail minor occurs. Both recursions start at 1 in dimension zero.')
sub('Inclusion-exclusion')
para('There are $Δ_{u}(S)Δ_{v}(S)$ ordered lists satisfying all selected rows. Inclusion-exclusion removes all forbidden triples. Taking sublists then gives $C(u,v,k)>0$ exactly when $k ≤ τ^{*}(u,v)$. The counting argument is a special case of the general framework in [6, Theorem 5.4].')
done()
page(11,'The prime exponent','8   When does a prime power suffice?')
para('Let $L$ be the least period, which divides $P(m)$ by page 4. Fix $p^{a} ∥ m$ and $r=m/p^{a}$. For a height $s$ prime to $p$, the product lemma bounds the maximum at height $sp^{b}$ by $p^{a}τ^{*}(r,s)$. Call a level $b$ successful if this bound is attained for all $s ∣ P(r)$. These divisors are prime to $p$ because $P(r)$ uses only primes of $r$.')
block('AMPLIFICATION CRITERION     /     ONE PRIME AT A TIME',[
    'v_{p}(L) ≤ b    ⇔    τ(m,sp^{b}) = p^{a} τ^{*}(r,s)   for every   s ∣ P(r).'])
sub('From a period to equality')
para('Suppose $M$ is any period and $v_{p}(M) ≤ b$. At level $B_{p}$ the product lemma gives equality. Apply the gcd reduction on page 4 with period $M$ at this height. The resulting height divides $sp^{b}$, so')
eq('p^{a} τ^{*}(r,s) = τ(m,gcd(sp^{B_{p}},M)) ≤ τ(m,sp^{b}) ≤ p^{a} τ^{*}(r,s).')
para('This proves success. With $M=L$ it gives the forward implication and shows that each prime can be treated separately.')
sub('From equality to a period')
para('Suppose $b$ succeeds. Equality then holds for every $s$ prime to $p$ and every level $j ≥ b$. Indeed put $t=gcd(s,P(r))$. We have $τ^{*}(r,s)=τ^{*}(r,t)$ by Theorem 1 or by the constant list maximum when $r=1$. Now')
eq('p^{a} τ^{*}(r,t) = τ(m,tp^{b}) ≤ τ(m,sp^{j}) ≤ p^{a} τ^{*}(r,s).')
para('Truncating the exponent of $p$ in any height to $b$ therefore preserves the answer. Follow this truncation by gcd reduction with $L$. The resulting height divides both the original height $n$ and $M=(L/p^{v_{p}(L)})p^{b}$. By monotonicity we may replace $n$ by $gcd(n,M)$ without changing the answer. Thus $M$ is a period. Since $L ∣ M$, we get $v_{p}(L) ≤ b$.')
sub('Recording the failed levels')
para('At a successful level every attainable size $k$ at $(r,s)$ gives an attainable size $p^{a}k$ at $(m,sp^{b})$. Thus $D_{p,b}=0$. At an unsuccessful level choose a failing divisor $s$ and put $k=τ^{*}(r,s)$. The product lemma forces $b<c+ℓ_{p}(k)$ and both count tests in the summand hold. Hence')
eq('D_{p,b}>0    ⇔    b<v_{p}(L).')
para('The product lemma gives $v_{p}(L) ≤ B_{p}$. Once we prove $F_{p} ≤ v_{p}(L)$, the sum on page 9 counts precisely the difference between $v_{p}(L)$ and $F_{p}$.')
done()

page(12,'The lower divisor','9   Counting line directions in layers')
para('Fix any period $M$. Write $d=p^{a}$ and $b=v_{p}(M)$. Apply the first half of the criterion on page 11 with $s=1$, then transpose the torus and remove the coprime factor $r$ as on page 4. We obtain $2d$ points on $T(d,p^{b})$. At most two points have any given second coordinate, so $b ≥ a$. Write $b=a+h$.')
sub('A matching point in every required row')
para('Fix a cap point $A$. For any $t$ modulo $d$, each fiber of $x-t(y-y_{A})$ modulo $d$ is a line of direction $(t,1)$. Thus each residue has exactly two points. For a target $x$, sum over $t$. A point $B$ contributes the number of solutions of $t(y_{B}-y_{A}) ≡ x_{B}-x$ modulo $d$. Hence')
eq('2d = ∑_{B} g_{B} [g_{B} ∣ x_{B}-x],        g_{B}=gcd(y_{B}-y_{A},d).')
para('Suppose $x ≡ x_{A}$ modulo $p^{j}$ with $j<a$. Changing the target from $x_{A}$ to $x$ preserves all contributions with $g_{B} ≤ p^{j}$. If no point matched both $x$ and $y_{A}$ modulo $p^{j+1}$, every other contribution at the new target would vanish. The loss of the old contribution of $A$ contradicts the identity.')
para('Use such a matching point as the new center and repeat for each higher digit. This gives a point in the exact row $x$ while retaining agreement with $y_{A}$ modulo $p^{j+1}$. Thus at least $p^{a-j}-p^{a-j-1}$ points $B$ have $X=x_{B}-x_{A}$ of order $j$ and $Y=y_{B}-y_{A}$ divisible by $p^{j+1}$.')
sub('How many directions does one layer use?')
para('Count lines through $A$ with directions $(t,p^{i})$ for $1 ≤ i ≤ h$ and units $t$ modulo $d$, together with $(1,p^{h}t)$ for nonunits $t$ modulo $d$. Each parameter admits at most one other cap point. Every point selected in layer $j$ uses at least $p^{j}$ parameters.')
para('If $p^{j+h+1} ∣ Y$, solve $tX ≡ Y/p^{h}$ modulo $d$. All $p^{j}$ solutions are nonunits. Taking $X$ steps in direction $(1,p^{h}t)$ reaches $B$. Otherwise put $i=v_{p}(Y)-j$, so $1 ≤ i ≤ h$. Solve $t(Y/p^{i}) ≡ X$ modulo $d$. All $p^{j}$ solutions are units. Taking $Y/p^{i}$ steps in direction $(t,p^{i})$ reaches $B$.')
para('In both cases the coefficient of $t$ has gcd $p^{j}$ with $d$. Dividing by $p^{j}$ gives one residue for $t$ modulo $p^{a-j}$, and each such residue has $p^{j}$ lifts modulo $d$.')
para('The layers are disjoint. Each uses at least $d-d/p$ parameters. Comparing the demand with the number available gives')
eq('a(d-d/p) ≤ h(d-d/p)+d/p.')
para('Thus $h ≥ a$ for odd $p$ and $h ≥ a-1$ for $p=2$. This gives $b ≥ F_{p}$, proving $m^{2} ∣ 2M$ and completing the proof of Theorem 3.')
done()

page(13,'Consequences and verification','10   Evaluating the formula')
para('If the starting exponent $F_{p}$ equals the upper bound $B_{p}$, the sum is empty. This fixes the entire exponent without any determinant calculations.')
block('TWO FAMILIES WITH NO CORRECTION TERMS',[
    'L(2^{a}) = 2^{2a-1}     for a ≥ 1,           L(p) = p^{2}     for odd primes p.'])
para('**Odd primes.** The formula $L(p)=p^{2}$ follows directly from Misiak et al. [7, Theorem 1.2]. At width $p$ the values are $2, p+1, 2p$ as $gcd(n,p^{2})$ is $1,p,p^{2}$, respectively. Thus $p^{2}$ is a period, and every period preserves the multiples of $p^{2}$, the only heights giving $2p$.')
para('An odd prime $p$ dividing $m$ exactly once also contributes $p^{2}$ whenever $p ≥ 2m/p$. For the binary family, both bounds at width $1024=2^{10}$ equal $2^{19}=524288$.')
sub('When a correction is needed')
para('At width $58=2 × 29$, the exponent of 29 is 2. At 2 the bounds are $F_{2}=1$ and $B_{2}=6$. Theorem 2 gives the exact exponent 5. Levels 1 to 4 fail and level 5 succeeds.')
y-=8
for z in range(5):
    x=X+z*99
    c.setFillColor(pale if z<4 else sea)
    c.roundRect(x,y-38,93,38,3,fill=1,stroke=0)
    text(x+46.5,y-14,f'Level {z+1}','SansB',10,sea if z<4 else pale,'center')
    text(x+46.5,y-28,'+1' if z<4 else '0','Bold',11,ink if z<4 else pale,'center')
y-=48
eq('E_{2} = 1+4 = 5,          L(58) = 2^{5} × 29^{2} = 26912.')
para('**Computation.** The direct sum for $C(6,6,6)$ has $2^{480}$ terms. Lean uses Bézout elimination and processes subsets recursively. The cost remains exponential. The short evaluations above bypass these sums.')
sub('Formal proof and prior work')
para('Torus.closed_all_widths proves Theorem 3 for sets of distinct points. Torus.period_iff_formula_dvd classifies all positive shifts. Both use only the standard axioms of Lean 4.',11.2,15.4)
para('Henriksson [4, Lemma 3, Theorem 4 and Corollary 6] gives the construction and finite test. His period equals $P(m)$ except at $m ≡ 2$ modulo 4, where it is twice as large. Skotnica [5] gave binary attainment. We prove minimality. We make no priority claim.',11.2,15.4)
para('**AI authorship.** OpenAI Codex generated the arguments, Lean proofs, tests and paper under the pen name GPT 6.3 Astra. Rodrigo Amaral is the publisher only. The pen name does not identify a model version.',10.6,14.4,gap=5,color=soft)
rule(X,129,W-X)
text(X,115,'ADDITIONAL REFERENCES     /     CLICK TO OPEN','SansB',9,sea)
for i,(ref,url) in enumerate([
    ('[4]  A. Henriksson, An explicit period and a polynomial formula for no three in line on finite tori. Preprint (2026).','https://zenodo.org/records/24969680'),
    ('[5]  M. Skotnica, No-three-in-line problem on a torus. Seminar slides (2019), p. 11.', 'https://kam.mff.cuni.cz/~dsemweb/1920/skotnica.slides.pdf#page=11'),
    ('[6]  Y. Liu, T. N. Tran and M. Yoshinaga, G-Tutte polynomials and abelian Lie group arrangements. IMRN (2021).', 'https://arxiv.org/pdf/1707.04551#page=17'),
    ('[7]  A. Misiak et al., A note on the no-three-in-line problem on a torus. Discrete Mathematics 339 (2016), 217–221.', 'https://arxiv.org/pdf/1406.6713#page=2')]):
    yy=101-i*13
    text(X,yy,ref,'Sans',9.4,soft)
    c.linkURL(url,(X,yy-2,W-X,yy+9),relative=0)
done()
page(14,'Theorem 4    /    Repeated odd primes','11   A stronger restriction on every period')
para('For an odd prime $p$, the least period at width $p$ follows from Misiak et al. [7], as explained on page 13. At higher powers, the geometry of the low digits forces an extra factor of $p$.')
block('THEOREM 4     /     VERIFIED IN LEAN 4     /     ODD PRIMES p',[
    'If   p^{a} ∥ m   and   a ≥ 2,    then   p^{2a+1} ∣ M   for every period M.',
    'In particular,    L(p^{2}) = p^{5}.'])
para('Together with page 12 this multiplies the lower divisor by every odd prime whose square divides $m$, each such prime just once. At width $225=3^{2} × 5^{2}$ it raises the divisor from 50,625 to 759,375. The upper bound on page 1 already gives $p^{5}$ at width $p^{2}$.')
sub('A graph selected from a full cap')
para('The first paragraph on page 12 implies that a period with $v_{p}(M) ≤ 2a$ would give a full cap of $2p^{a}$ points at height $p^{2a}$ by monotonicity. We rule this out. First we select one point for each horizontal coordinate, starting with a fixed vertical residue modulo $p$.')
para('Use the matching lemma on page 12 to choose one representative for each next horizontal digit, preserving one more vertical digit. Iterate until the entire horizontal coordinate is prescribed. Translate the initial vertical residue to zero. This leaves a graph of points $(x,pz_{x})$, with $x$ running through the residues modulo $p^{a}$, satisfying')
eq('p^{j} ∣ x-y    ⇒    p^{j} ∣ z_{x}-z_{y},        0 ≤ j ≤ a.')
para('We prove that no such graph can be a cap. This stronger formulation will let us reduce the exponent without first reconstructing a full cap.')
sub('The first case, a = 2')
para('Fix a point $A$ of the graph. Consider its column, its group and its cell. These are nested sets. The column contains $p$ points and the group is a union of whole columns.')
rows=[('Set','Values shared with A','Size'),('Group','z modulo p','g'),('Column','x modulo p','p'),('Cell','x modulo p and z modulo p²','n')]
for idx,row in enumerate(rows):
    if idx%2==0:
        c.setFillColor(pale)
        c.rect(X,y-22,wide,22,fill=1,stroke=0)
    for dx,s in zip([12,122,429],row):
        text(X+dx,y-15,s,'SansB' if idx==0 else 'Sans',10.7,sea if idx==0 else ink)
    y-=22
y-=8
para('In particular $p ∣ g$. To finish the square case we count partners of $A$ in two families of directions.',11,15.4,color=soft)
done()

page(15,'Theorem 4    /    Base case','12   A parity obstruction on a prime square')
para('In each family, a partner is another graph point with the same displayed residue as $A$. Take $t$ modulo $p^{2}$. The first family uses units only, the second all parameters.')
eq('U_{t} = x-tz   mod p^{2},                  V_{t} = z-ptx   mod p^{3}.')
para('Equality of residues puts the two points on a common line of direction $(t,p)$ or $(1,p^{2}t)$ respectively. Each parameter therefore admits at most one partner. Count contributions from the sets on page 14 by solving the corresponding linear congruences in $t$.')
para('Each point outside the group uses one unit parameter in the first family. Each point in the column outside the cell uses $p$ unit parameters. In the second family, each point in the group outside the column uses one parameter, and each other point of the cell uses $p$. Thus')
eq('p^{2}-g+p(p-n) ≤ p^{2}-p,                  g-p+p(n-1) ≤ p^{2}.')
para('It follows that $p^{2}+p ≤ g+pn ≤ p^{2}+2p$. Since $p ∣ g$, only the endpoints are possible. Call a point saturated at the upper endpoint. All its second-family parameters have partners. At the lower endpoint all unit parameters of the first family have partners. If there were no saturated point, the classes of $U_{1}$ would partition $p^{2}$ points into pairs, impossible for odd $p$.')
sub('Project a line one digit down')
para('Fix $t$ and take the class of $A$ under $z-ptx$ modulo $p^{2}$. Inside the column this class is the cell. Each outsider in the class is a partner for precisely one $V_{s}$ with $s ≡ t$ modulo $p$, since its horizontal difference is a unit. An internal partner for one such $s$ works for all $p$ of them. The class thus has size at most $n+p$, and an internal partner excludes all outsiders.')
para('If $A$ is saturated and there is an outsider, all $p$ partners must be outsiders. So the projected class has size $n+p$. Connect $A$ to any point $D$ of its group outside its column by a second-family line. The projected class is the same at both ends, so $n_{A}+p ≤ n_{D}+p$. The common value of $g$ forces $n_{D}=n_{A}$ and $D$ is saturated.')
sub('An odd column cannot be paired')
para('At a saturated point, $g ≤ p^{2}$ and $n ≤ p$ imply $n ≥ 2$ and $g ≥ 2p$. Join two points of its cell by a second-family line. The projection is the cell alone. All its points are saturated, so this direction pairs them within the cell. Thus every saturated cell is even. A second column in the group consists entirely of saturated cells, contradicting its odd size $p$.')
done()

page(16,'Theorem 4    /    Digit structure','13   Counting the nonzero slopes')
para('Return to the graph on page 14 with $a ≥ 2$. Put $H=p^{a-1}$. From a fixed point, charge a partner of horizontal difference $X$ of order $j$ the weight $p^{j}$. At each order $0 ≤ j < a$ the total is $(p-1)H$. Write $Z$ for the difference in the divided vertical coordinate $z$.')
sub('A capacity of H per class')
para('Use classes $(d,r)$ with $0 ≤ d < a$ and $r$ a nonzero residue modulo $p$. Also allow $r=0$ at $d=a-1$. Charge the partner to the class when')
eq('Z ≡ p^{d} r X    mod p^{j+1+d}.')
para('Every partner has such a class. Remove up to $a-1$ factors of $p$ from $Z/p^{j}$ and divide the residue by the unit $X/p^{j}$. For a partner in the class, $Z ≡ p^{d} t X$ modulo $p^{a+d}$ has $p^{j}$ solutions $t$ modulo $p^{a}$, all reducing to $r$. Each solution admits at most one partner. For a unit $t$ the direction is $(t^{-1},p^{d+1})$, using the inverse modulo $p^{a}$. Otherwise $d=a-1$ and the direction is $(1,p^{a}t)$.')
para('The $a(p-1)+1$ classes have capacity just $H$ above the total required. Reserve the $p-1$ classes with $d=0$ and the class $V=(1,1)$. Their combined charge is at least $(p-1)H$.')
sub('At most one active vertex on each path')
para('The tree groups inputs by their low digits. At depth $j$, the next input digit $i$ fixes the next output digit $f(i)$ by page 14. Call a vertex active if $f$ is nonconstant. Each child with a different output uses a whole class $(0,r)$ through a point in child $i$, with $r$ the slope between the two digit pairs. There are $p^{a-j-1}$ partners of weight $p^{j}$. All these partners share the slope $r$ and together use its full capacity $H$. Distinct partner branches must therefore use distinct slopes, even across depths. Since $V$ contributes at most $H$, each path uses either $p-2$ or $p-1$ nonzero slopes.')
para('Take an active vertex with no active descendants. The slopes still available from above form a set $S$ common to its children. The fiber sizes of $f$ are $p-|S|$ or $p-|S|+1$. The smaller size occurs, since a common larger size would be a proper divisor of the prime $p$ greater than one.')
para('Let $G$ be a smaller fiber. At each $x$ in $G$ all slopes in $S$ occur. Their product has constant nonzero numerator, so $∏_{y ∉ G}(x-y)$ is constant nonzero on $G$. This polynomial vanishes elsewhere. If $|G| ≥ 2$ its degree is below $p-1$, so its sum over the field is zero, a contradiction. Thus $|S|=p-1$. No ancestor is active, and the fiber sizes are one or two.')
done()

page(17,'Theorem 4    /    Descent','14   Forcing the first digit to vary')
para('Every path has an active vertex because $p-2>0$. At an active vertex, the $p$ pairs $(i,f(i))$ have no collinear triple. For nonzero slopes this follows from the capacity argument, and for slope zero from the fiber sizes. In each of the $p$ finite directions, at most $p-1$ points have a partner by parity. Counting all $p(p-1)$ ordered pairs gives equality in every direction. Thus $p-1$ inputs lie in double fibers and exactly one in a singleton.')
sub('The parent of a deepest active vertex')
para('Suppose this parent exists, at depth $h$. It and all its ancestors are inactive. Every one of its children must be active since no deeper activity is possible. Group points inside the parent into $p^{2}$ blocks according to their two next digits $(i,j)$. The output digit at $h$ is constant, and that at $h+1$ is $f_{i}(j)$. Project the blocks onto lines of fixed $f_{i}(j)-i$.')
para('Write $ℓ$ for the number of blocks on a projected line and $k$ for the number with the same $i$ on that line. Thus $k$ is one or two. Count class $V$ of page 16 in units of $p^{a-2}$. The contribution from outside the parent is a fixed integer $e$. For a split at depth $u<h$, the test uses only the first $u+1$ horizontal and $u+2$ output digits. Each partner block with fixed first $u+2$ input digits has $p^{a-u-2}$ points of weight $p^{u}$, one unit.')
para('Other children of the parent contribute $ℓ-k$. Inside the same child, a split at depth $u$ contributes either zero or $p$ units per partner branch. Inactivity below the split fixes the output through digit $u+1$, so all $p^{a-u-1}$ points in that branch agree on the test. When $k=2$ only $p-2$ nonzero slopes were used, forcing $V$ to be full. We obtain')
eq('ℓ+e ≤ p+k,                k=2   ⇒   ℓ+e ∈ {2,p+2}.')
para('The average line size is $p$. Since some block is a singleton, $e ≤ 1$. For $e=0$, a line of size $p+2$ would consist entirely of doubles, violating parity. Every double then occupies a line of size two. There are $p(p-1)/2 ≥ p$ doubles, with no line left for singletons. For $e=1$, every double lies on a line of size $p+1$ made entirely of doubles, forcing $p+1 ∣ p(p-1)$, also impossible.')
sub('Reduce the exponent')
para('Only the root can be active. Within one child all pairs have vertical order in $z$ strictly above their horizontal order. Restrict to that child, translate and divide the horizontal coordinate by $p$ and the original vertical coordinate by $p^{2}$. A line would lift to a line. The resulting graph satisfies the same hypotheses at exponent $a-1$. For $a>2$, repeated descent contradicts page 15 and proves Theorem 4.')
done()

page(18,'Theorem 5    /    Base seven','15   A shorter period at powers of seven')
block('THEOREM 5     /     VERIFIED IN LEAN 4     /     a ≥ 1',[
    '7^{⌊5a/2⌋}    is a period at width    7^{a}.',
    'L(343) = 7^{7} = 823543.'])
para('Encode two horizontal digits at a time. For $x=i+7j$ with $0 ≤ i,j < 7$, the following table gives $E(x)$, with rows indexed by $j$ and columns by $i$.')
grid=[[49,50,53,51,247,249,246],[343,1030,1719,345,639,2013,1324],
      [1372,1716,2062,1374,1668,2356,2010],[1078,736,396,1080,1276,592,932],
      [1764,393,1425,1766,1962,1621,589],[1029,687,347,1031,1325,641,981],
      [2058,1373,690,2060,2354,984,1667]]
for j in range(-1,7):
    if j%2:
        c.setFillColor(pale)
        c.rect(X,y-17,wide,17,fill=1,stroke=0)
    for i in range(-1,7):
        val='j  /  i' if i==j==-1 else str(max(i,j)) if min(i,j)<0 else str(grid[j][i])
        text(X+30+(i+1)*61,y-12,val,'SansB' if min(i,j)<0 else 'Sans',10,sea if min(i,j)<0 else ink,'center')
    y-=17
y-=10
para('The kernel checks all 1,176 pairs and 18,424 triples. The order of an output difference is at least the input order and at most two more. For distinct $x,y,z$ put $u=y-x$, $v=z-x$, $s=E(y)-E(x)$, $t=E(z)-E(x)$ and $d=gcd(2401,s,t)$. The table satisfies')
eq('49d ∣ 2401u,       49d ∣ 2401v,       49d ∤ ut-vs.')
para('Lifting the inputs modulo 49 and the outputs modulo 2401 therefore preserves a nonzero determinant modulo $49d$. Put $F_{0}=0$, use the square digit modulo 7 for $F_{1}$ and define')
eq('F_{a}(x) = E(x mod 49) + 7^{5} F_{a-2}(⌊x/49⌋).')
para('Use $N=⌊5a/2⌋-1$ output digits. For $a=1$ the square digit excludes triples by page 3. For $a ≥ 2$ three distinct initial blocks are handled by the table. If just two blocks agree, that pair has output order at least three above input order, while the other pair has excess at most two. If all agree, divide out 49 horizontally and $7^{5}$ vertically and repeat. Adding the label below these digits as on page 2 gives the product lemma with $N$ in place of $c(7,a)$.')
para('For width $7^{a}$ one label digit suffices. Theorem 4 forces $7^{7}$ at width 343, proving minimality. The files TorusSeven.lean and TorusOddPowers.lean give the formal statements.',11,15.3,color=soft)
done()
page(19,'Theorem 6    /    Prime cubes','16   A conic construction for every prime p ≥ 7')
block('THEOREM 6     /     VERIFIED IN LEAN 4     /     PRIME p ≥ 7',[
    'L(p^{3}) = p^{7}.       In particular,   L(1331) = 19487171.',
    'For a ≥ 1,   p^{⌊5a/2⌋}   is a period at width   p^{a}.'])
para('We replace the table on page 18 with two conics over the field of $p$ elements. Choose a nonsquare $d$ and put $A(x)=1$ if $x^{2}-d$ is square and $A(x)=0$ otherwise. On the first class take $e=1$ and on the second take $e=d$. For each input in its class there are two ordinates satisfying',11.6,16.3)
eq('Q(x,y) = y^{2}-e x^{2} = -ed.')
para('Indeed $y^{2}=e(x^{2}-d)$ is a nonzero square in both cases. We will select one ordinate per input so that for any two selected points on the same conic the norm $Q$ of their difference is nonsquare.',11.6,16.3)
def conic_panel(x0,e):
    d=2
    pts=[(x,z) for x in range(11) for z in range(11) if (z*z-e*(x*x-d))%11==0]
    a,b=pts[0]
    squares={i*i%11 for i in range(11)}
    chosen=[(x,z) for x,z in pts if (x,z)==(a,b) or ((z-b)**2-e*(x-a)**2)%11 not in squares]
    assert len(pts)==2*len(chosen)==2*len(set(x for x,_ in chosen))
    assert all(((z-w)**2-e*(x-r)**2)%11 not in squares for x,z in chosen for r,w in chosen if x!=r)
    c.setFillColor(pale)
    c.roundRect(x0,y-152,239,152,6,fill=1,stroke=0)
    text(x0+13,y-17,'A = '+str(2-e)+'      /      e = '+str(e)+'      /      '+str(len(chosen))+' selected','SansB',10,sea)
    for x in range(11):
        for z in range(11):
            a0=x0+29+x*19
            b0=y-126+z*9.7
            if z==0: text(a0,y-142,str(x),'Sans',8,soft,'center')
            if x==0 and z%2==0: text(x0+15,b0-2.6,str(z),'Sans',8,soft,'right')
            if (x,z) in chosen:
                c.setFillColor(sea)
                c.circle(a0,b0,3.55,stroke=0,fill=1)
            elif (x,z) in pts:
                c.setStrokeColor(gray)
                c.setLineWidth(0.9)
                c.circle(a0,b0,3.2,stroke=1,fill=0)
            else:
                c.setFillColor(line)
                c.circle(a0,b0,0.8,stroke=0,fill=1)
conic_panel(X,2)
conic_panel(X+250,1)
y-=158
para('**Example.** At $p=11$ take $d=2$. Filled circles are selected, open ones are discarded. Together the panels cover every horizontal digit exactly once. Ordinates are shown before the changes on page 20.',10.6,14.4,5,color=soft)
sub('A triangle identity')
para('For three distinct points $P,R,S$ on one conic, put $U=R-P$ and $V=S-P$. Then',11.6,16.2,5)
eq('Q(U) Q(V) Q(V-U) = (2e det(U,V))^{2} d.',12.9,6)
para('Let $B((x,y),(a,b))=yb-exa$. In the Gram determinant of $P,U,V$, which is zero, substitute $2B(P,U)=-Q(U)$ and $2B(P,V)=-Q(V)$. Expanding and using $Q(U)Q(V)-B(U,V)^{2}=-e det(U,V)^{2}$ gives the identity. No chord has norm zero. Otherwise $Q(U)=B(P,U)=0$ gives $det(P,U)=0$, forcing $U=0$ since $Q(P)≠0$. Thus the product is nonsquare, and the points are noncollinear.',11.4,16.1,7)
para('Fix $O$ on the conic. Keep $O$ and each $P$ with $Q(P-O)$ nonsquare. The identity makes every chord between retained points nonsquare in norm. A vertical pair has square chord norm. Applied to that pair and $O$, the identity selects exactly one point of the pair. If $O$ is in the pair it is the one retained.',11.4,16.1)
done()

page(20,'Theorem 6    /    Secant slopes','17   Three directions to avoid')
para('On one of the selected graphs the slope $r$ of a secant satisfies $Q(Δx,Δy)=(Δx)^{2}(r^{2}-e)$. So the secants avoid every member of')
eq('M_{e} = {r : r^{2}-e is square, including zero}.')
para('Changing the ordinate from $y$ to $(y-vx)/k$, where $k ≠ 0$, sends the slope $r$ to $(r-v)/k$. We can use different changes on the two graphs. The aim is to make the ordinates distinct within each graph and to exclude two more slopes that would interfere when we combine columns.')
sub('The class A = 0')
para('Choose three distinct elements $v,b,h$ of $M_{d}$. Indeed $(u+d/u)/2$ for $u ≠ 0$ lies in $M_{d}$, since its square minus $d$ equals $((u-d/u)/2)^{2}$. The map has at most two inputs per value by the quadratic equation for $u$. This gives at least $(p-1)/2 ≥ 3$ values.')
para('Set $k=b-h$ and $c=(b-v)/k$. The three transformed values are $0,c,c-1$. Neither 0 nor 1 is possible for $c$. If $c=2$, exchange $b,h$ to obtain $1-c=-1$. Thus $c$ avoids $0,1,2$.')
sub('The class A = 1')
para('Here put $t=c-1$ and $λ=(t-1)/t$, so $λ ≠ 0,1$. We want three missing slopes $0,t,t-1$. First find $X,Y$ such that $X^{2}-1=λ(Y^{2}-1) ≠ 0$. Take $u=-1$ unless $λ=-1$, in which case take $u=2$. Put')
eq('w = 2(λu-1)/(1-λu^{2}),          X=1+w,          Y=1+uw.')
para('These solve the equation by substitution. The denominator and $w(w+2)$ are nonzero since $p ≥ 7$. Set $v=1$ and $k=2/((X^{2}-1)t)$. The numbers $1,1+kt,1+k(t-1)$ all belong to $M_{1}$. For the last two, subtracting 1 from their squares gives $(ktX)^{2}$ and $(k(t-1)Y)^{2}$.')
para('**Example from page 19.** In the first panel $M_{2}={0,4,5,6,7}$. Use $v=0,b=4,h=5$ to get $c=7$. In the second panel $M_{1}={1,2,4,7,9,10}$. Taking $v=1,k=5$ sends $1,9,4$ to $0,6,5$.',11.1,15.4,5,color=soft)
sub('The two graphs together')
para('Write $B(x)$ for the transformed ordinate. Within either value of $A$ the graph is an arc and the $B$ values are distinct. For $x ≠ y$ with $A(x)=A(y)$, the missing slopes give, for every $z$,')
eq('(B(y)-B(x))/(y-x) ≠ c-A(x)-A(z).')
para('The right side is always nonzero. These are precisely the properties used in the code.',11.1,15.3,color=soft)
done()

page(21,'Theorem 6    /    Two-digit code','18   From arcs to the least period')
para('Write $[i]$ for the least representative of a field element. Set $σ_{i}=1$ if $[i] ≤ [-i]$ and $σ_{i}=-1$ otherwise. Put $δ_{i}=-2i$ for $i ≠ 0$ and $δ_{0}=1$. Define')
eq('G_{i}(x) = A(x)   if   σ_{i}=1,   and   c-A(x)   otherwise,        J_{i}(x)=σ_{i}B(x)/δ_{i}.',12.1)
para('The two-digit input $[i]+p[x]$ receives the four-digit output')
eq('E([i]+p[x]) = [i^{2}] + p^{2}[G_{i}(x)] + p^{3}[J_{i}(x)].')
para('For a distinct pair, the output order is at least the input order and at most two more. In one column $i$, equal $G$ values force different $J$ values. Opposite nonzero columns have disjoint $G$ values because $c-A(x)-A(z)$ never vanishes. Other column pairs have different squares.')
sub('No three distinct inputs have collinear lifts')
para('Take arbitrary integer lifts horizontally modulo $p^{2}$ and vertically modulo $p^{4}$. Suppose the determinant of their differences is zero.')
para('**Three columns.** Reduction modulo $p$ would make three points $(i,i^{2})$ collinear.')
para('**One column.** Divide horizontal differences by $p$ and vertical differences by $p^{2}$. Modulo $p$ this gives collinearity for $G_{i}$. Two of its three values agree, so all must agree. Dividing the vertical differences by one more $p$ gives collinearity for $J_{i}$ within one class, contradicting the arc property.')
para('**Two columns.** Take inputs $(i,x),(i,y),(j,z)$ with $i ≠ j$. Compare the two differences from the first point. At order one a zero determinant forces $j^{2}=i^{2}$, so $j=-i$. At order two it forces $G_{i}(x)=G_{i}(y)$. At order three the equality becomes')
eq('(y-x)(G_{j}(z)-G_{i}(x)) = (J_{i}(y)-J_{i}(x))(j-i).')
para('Since $j-i=δ_{i}$, cancelling $σ_{i}$ gives exactly the slope forbidden on page 20.')
sub('Repeat the blocks')
para('Now apply the recursion on page 18 with $p$ in place of 7. A distinct internal pair of order $j ≥ 2$ uses at most $j+3$ digits in the comparison. These are available since $a ≥ 3$ then implies $⌊5a/2⌋-1 ≥ a+2$. With one label digit the resulting period is $p^{⌊5a/2⌋}$. For $a=3$, Theorem 4 forces $p^{7}$ and proves minimality. At larger exponents the bounds can differ.')
para('TorusPrimeCubes.lean proves both directions for every shift when $p ≥ 7$. The next three pages treat three and five, completing the classification.',11,15.3,color=soft)
done()

def reference(link,label):
    global y
    text(X,y-7,label,'SansB',10.3,sea)
    c.linkURL('https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/'+link,
              (X,y-12,X+pdfmetrics.stringWidth(label,'SansB',10.3),y+3),relative=0)
    y-=23

page(22,'Theorem 7    /    Complete classification','19   Least periods at every prime cube')
block('THEOREM 7     /     VERIFIED IN LEAN 4     /     EVERY PRIME p',[
    'L(2^{3}) = 2^{5},        L(5^{3}) = 5^{8},',
    'L(p^{3}) = p^{7}    for   p = 3    or    p ≥ 7.'])
para('Every period is a positive multiple of the indicated number, and every such multiple works. At two, the binary formula gives 32. Theorem 6 covers all primes from seven on. For three and five, Theorems 1 and 4 leave just two candidates, $p^{7}$ and $p^{8}$.')
para('For any prime $p$ and $a ≥ 1$, let $e$ be the exponent of $p$ in $L(p^{a})$. Since the least period divides $P(p^{a})$, it is itself a power of $p$. The amplification criterion on page 11 has only the complementary width one to check here. Consequently')
eq('τ(p^{a},p^{b}) = 2p^{a}     ⇔     b ≥ e.')
sub('Width 27 reaches the lower bound')
para('Write $x=u+9k$ with $0 ≤ u < 9$ and $0 ≤ k < 3$. For each $x$ use $t=0,1$ to place two points with vertical coordinates given by this table and formula.')
y-=4
c.setFillColor(pale)
c.roundRect(X,y-43,wide,43,4,fill=1,stroke=0)
for i,row in enumerate([['u',*range(9)],['f(u)',0,36,18,75,9,57,21,24,3]]):
    for j,v in enumerate(row):
        text(X+wide*(j+.5)/10,y-15-i*19,str(v),'SansB' if j==0 else 'Sans',11.3,
             sea if j==0 else ink,'center')
y-=55
eq('y = t + 3f(u) + 729(k^{2} mod 3)      (mod 2187).')
para('For distinct $u,v$, the order at three of $f(v)-f(u)$ is between that of $v-u$ and two more. For $u<v<w$, put $d=gcd(81,f(v)-f(u),f(w)-f(u))$. The determinant of the two differences from $(u,f(u))$ is nonzero modulo $9d$. Each of $81(v-u)$ and $81(w-u)$ is divisible by $9d$. Thus changing the horizontal lifts by multiples of nine and the vertical lifts by multiples of 81 preserves the determinant modulo $9d$. Lean checks the 36 pairs and 84 triples by reduction.',11.4,16)
para('For a common label $t$, cancel three vertically. The determinant test handles three different low pairs. With two equal pairs, the internal difference gains at least three powers of three vertically, more than the external difference can gain. If all pairs agree, divide out nine horizontally and $3^{5}$ vertically to obtain a parabola over the field of three elements. With two labels, the difference between labels is a unit and the equal-label pair gains at least one vertical power. Thus the 54 points form a cap. The same code works in successive pairs at all powers of three.',11.4,16)
reference('TorusFivePrimeCubes.lean','Lean proof   /   Torus.all_prime_cubes_iff')
done()

page(23,'Theorem 7    /    Width 125','20   The obstruction at five')
para('A cap with 250 points at height 78,125 would force a highly constrained table. We outline the reduction here and on page 24. The linked proof guide gives the intermediate statements and their complete Lean proofs.')
sub('The finite test')
para('Suppose $L(125)=5^{7}$. Select one point above each horizontal coordinate $x$ using the compatible representatives of the digit argument. After translation these points have coordinates $(x,5T(x))$, where $0 ≤ x < 125$ and $0 ≤ T(x) < 5^{6}$. The function preserves congruence modulo 5 and 25.')
para('For each fixed $x$, take $0 ≤ d ≤ 3$ and $0 ≤ t < 125$. Require $5 ∤ t$ unless $d=3$. At most one other input $u$ can satisfy')
eq('T(u)-T(x) ≡ 5^{d}t(u-x)     (mod 5^{3+d}).')
para('Two partners would give a single line through three points. Conversely every such line produces a pair of partners in one of these directions, by taking a difference, dividing out its common horizontal power of five and inverting the remaining unit. A valid table would give a cap with 250 points by taking both vertical translates $5T(x)$ and $1+5T(x)$. Thus the test is exact.')
sub('Where the table could vary')
para('Write the inputs and outputs in base five, starting with the least significant digit. Each digit takes a value from zero to four.')
eq('x = r + 5i + 25k,        T(x) = a + 5F + 25A + 125B + 625C + 3125D.',12.1)
para('Call $r$ the block, $i$ the row within it and $k$ the position. Initially $a$ depends only on the block and $F$ only on the block and row. The proof in TorusFiveFlat.lean and the subsequent digit lemmas eliminates variation in $a$. A whole block then has constant $F$. Propagating this information forces agreement on at least 21 rows, and finally on all 25. Thus all outputs would agree modulo 25.')
para('For $A$ the restrictions go the other way. No row is constant. Within a block no value occurs more than 17 times. Count each value in each block. In the plane of pairs $(r,A)$ a line of nonzero slope cannot pass through three distinct blocks with counts of at least eleven, eight and eight, respectively. These conclusions follow by counting the directions still available to the points in each row.')
reference('graph-work/finite-test.md','Finite criterion   /   Congruences and compatible representatives')
reference('graph-work/all-prime-cubes.md','Proof guide   /   The reduction to a constant prefix')
done()

page(24,'Theorem 7    /    Finite check','21   From five rows to a contradiction')
sub('Compressing the search')
para('Each row contributes a vector of five frequencies for $A$. Its five positions avoid nonhorizontal triples in the plane of pairs $(k,A)$. Only 55 vectors are possible and five constant rows have already been excluded. The paired-row argument forces a row with at least three copies of a value. Move this row to zero and relabel its repeated value as zero. After scaling, the first two counts are three and two or four and one.')
para('An inclined line through the rows in the $(i,A)$ plane selects one count per row. If at least three rows contribute, their sum is at most six. Lean checks the remaining possibilities, excluding a partial choice as soon as it violates a necessary bound. TorusFiveDecode.lean proves that this test retains every admissible profile. A separate geometric argument eliminates the exceptional pattern with totals eleven, eight and six.')
sub('The three alternatives')
para('In each block two different values can now be chosen with counts at least eleven and eight, respectively. Moreover, at least one of the following must hold.')
for i,phrase in enumerate([
    'One chosen value occurs at least three times in each of three rows.',
    'One chosen value occurs four times in each of two rows.',
    'Both chosen values occur at least twice in every row.']):
    text(X+5,y-12,str(i+1),'SansB',11,sea)
    para(phrase,11.6,16.3,5,offset=24)
y-=5
para('The eleven, eight and eight obstruction on page 23 forces the same unordered pair in all five blocks. From either value, the other uses all four nonzero external slopes. Its own value in another block also reserves a direction at the last level.')
para('For a chosen value, groups of size at least three share a fourth digit, and the fifth digit is fixed within each group. Other large groups require distinct last-level directions. The reserved direction would put at least six points into a projection of capacity five. A triple has at most two free directions, and a quadruple at most one. These restrictions exclude alternatives 1 and 2.')
para('Under alternative 3, at least one row has three occurrences of the value with total at least eleven. This gives exactly the arrangement forbidden by the heavy-group lemma. Hence no table passes the test. The smaller period fails and the upper period is minimal.')
eq('L(125) = 5^{8} = 390,625.')
reference('TorusFiveExact.lean','Lean proof   /   No admissible table and the least-period theorem at width 125')
done()

page(25,'Theorem 8    /    Coprime factors','22   How prime powers combine')
block('THEOREM 8     /     VERIFIED IN LEAN 4     /     COPRIME u,v > 1',[
    'L(u)L(v) ∣ L(uv).'])
para('Every period $M$ at $uv$ is already a period at $u$. To see this, take a divisor $d$ of $P(u)$. Every prime factor of $d$ divides $u$, so $v$ is coprime to $d$. Removing the redundant cyclic factor at both heights and using the gcd reduction gives')
eq('τ(u,d) = τ(uv,d) = τ(uv,gcd(d,M)) = τ(u,gcd(d,M)).',12.1)
para('The finite period test proves the assertion. Interchange $u$ and $v$ and use the fact that their least periods divide powers of coprime integers.')
sub('The extra factor at a prime')
para('For $m=rq^{a}$ with $q$ prime, $a ≥ 1$, $r ≥ 1$ and $q ∤ r$, write $L(q^{a})=q^{e}$. Then')
eq('e ≤ v_{q}(L(m)) ≤ e + ⌈log_{q}(2r)⌉ - 1.')
para('To prove the upper bound, choose a full cap at height $q^{e}$. Select representatives $(x,Y_{x})$ as on page 14, so that $q^{j} ∣ x-y$ implies $q^{j+1} ∣ Y_{x}-Y_{y}$ for $0 ≤ j ≤ a$. For $h ≥ 0$, place $q^{h+1}$ labeled copies on the local grid of height $q^{e+h}$. The copy with label $i$ consists of')
eq('(x, i+q^{h}Y_{x}),        0 ≤ i < q^{h+1}.')
para('Any collinear triple of distinct indices must have three different labels. For three equal labels, divide the lifted vertical differences by $q^{h}$ to contradict the original cap. If two labels agree, let $j$ be the horizontal order of that pair. Its vertical difference is divisible by $q^{h+j+1}$. The other vertical difference has order at most $h$. The two terms in a determinant of lifts have different orders and cannot cancel.')
para('At most $2r$ labels are needed for a complementary cap. Choose $h=⌈log_{q}(2r)⌉-1$ and assign a different label to each point of that cap. Combine the two coordinates by the Chinese remainder theorem. The only possible local triples now have three distinct complementary points, which cannot lie on one line. The amplification test gives the upper bound. In particular, if $q ≥ 2r$ the exponent is exactly $e$.')
reference('graph-work/mixed-widths.md','Proof guide   /   Bounds for mixed widths')
done()

page(26,'Theorem 9    /    Mixed widths','23   A prime power times a larger prime')
block('THEOREM 9     /     VERIFIED IN LEAN 4     /     PRIMES q,p  AND  a ≥ 1',[
    'p > 2q^{a},     and either    (q=2, p ≥ 17)    or    p ≥ 12q+4    imply',
    'L(q^{a}p) = L(q^{a}) q^{⌈log_{q}(p+1)⌉-1}p^{2}.'])
para('Put $w=q^{a}$ and $L(w)=q^{e}$. The exponent of $p$ is two by page 25. For the other exponent we summarize the proof below. The full argument appears in the linked notes.')
sub('How many labels fit?')
para('Use $t ≥ 2$ labels, each $w$ times, on the $w$ by $q^{k}$ grid. Every collinear triple of distinct indices must have three different labels. The construction on page 25 attains the exact threshold')
eq('k ≥ e + ⌈log_{q} t⌉ - 1.')
para('Two labels already force $k ≥ e$. If $t ≥ 3$, partition by $x-cy$ modulo $w$ for any integer $c$. Each of the $w$ parts lies on a line and has at most $t$ occurrences, hence exactly one of each label. Two copies of a label with different vertical digits modulo $q$ could be brought together by choosing $c$. Each label therefore has a fixed digit. In each digit group subtract this digit and divide by $q$. The condition persists. At $k=e$ each group contains at most one label. Induction now gives $t ≤ q^{k+1-e}$.')
sub('Why the relevant number is p + 1')
para('At height $q^{k}p$, equality in the bound $w(p+1)$ gives an oval of size $p+1$ for each local row in the plane over the field of $p$ elements. The key step proves that all these ovals coincide. Induct on $a$, grouping rows by the first digit. If the group ovals differ, remove just the points common to all of them. At most four points per oval are lost. Counting through a largest group of matching labels forces the next vertical digit to agree on all retained occurrences. Repetition leaves too many points on one local line. Page 27 gives the count. The extra binary cases appear on page 30.',11.4,16)
para('The common oval supplies exactly $p+1$ labels. The label threshold is therefore necessary and sufficient. The other complementary heights, 1 and $p^{2}$, impose no larger threshold since $p > 2w$. This proves the formula. For instance $L(125 × 251)=5^{11} × 251^{2}=3,076,220,703,125$.')
para('For a prime cube times a prime, $p>2q^{3}$ already implies the other condition. At $q=2$ it requires $p≥17$, and at $q≥3$ we have $2q^{3}≥12q+4$.',11,15.2,color=soft)
reference('graph-work/linear-range.md','Proof guide   /   The common oval and the mixed-width formula')
done()
page(27,'Theorem 9    /    The new bound','24   Counting through the largest group')
para('Suppose $p ≥ 12q+4$. Write $P=p+1$ and $N=q-1$, so $P>12N+16$. Each group of rows $r$ in the induction on page 26 has an oval $S_{r}$. Suppose two of the ovals differ. Retain the tags $(r,x)$ for which $x$ belongs to $S_{r}$ but is missing from some other oval. At least $P-4$ tags remain in each group. Call $r$ the row of a tag.')
para('Start with zero digits fixed. If all retained occurrences agree in the digits fixed so far, the copies of each retained tag agree in the next digit $d$. For each $c$ over the field of $q$ elements, partition the tags by $r-cd$. Each part has at most $P$ entries. If it has at least three, its plane points are distinct and form an arc. These facts follow from the repeated-slice argument in the linked proof.')
sub('The available space')
para('Choose a largest collection with one row $r$ and one digit $z$. Let its size be $A$. For each nonzero $c$, the part containing this collection has size $P-D_{c}$. Each other row has at least $P-4-A$ tags of digit different from $z$. Each such tag joins our collection for a unique nonzero $c$. The sum of the part sizes is therefore at least $NA+N(P-4-A)$. Hence')
eq('∑_{c≠0} D_{c} ≤ 4N.')
para('Choose a row $u$ with $S_{u}≠S_{r}$. Let $B_{c}$ count the tags of row $u$ in our part whose point lies outside $S_{r}$. They have a single digit, so $B_{c}≤ A$. Put $U=∑ B_{c}$ and let $T$ count the nonzero slopes with $B_{c}>0$. At least $P-4$ tags of $u$ are outside $S_{r}$. At most $A$ have digit $z$, so $P≤A+4+U$. At each of the $T$ slopes the intersection bound of Appendix B gives $A≤2D_{c}+4$. Also $A+B_{c}+D_{c}≤P$. Summing gives')
eq('U ≤ TA ≤ 8N+4T,                3TA+2U ≤ T(2P+4).')
sub('Forcing the digit')
para('If $T=1$, then $A≤12$ and $P≤28$, impossible. If $2≤T≤N$, then $A>4N+12-4T$. Multiplication by $T$ contradicts the first bound since')
eq('T(4N+12-4T)-(8N+4T)=4(T-2)(N-T) ≥ 0.')
para('Thus $T=0$ and $A≥P-4>8q+4$. At any tilt the total deficit is at most $4q$. No part containing this collection can include an outside point, by Appendix B. All tags outside $S_{r}$ must therefore have digit $z$. Every different oval now has at least $P-4$ tags of digit $z$ and forces the same conclusion for points outside it. This covers all retained tags.',11.4,16)
reference('TorusFivePeakDigit.lean','Lean proof   /   Torus.Concentration.digit')
done()

page(28,'Theorem 10    /    Every prime','25   The least period at twice a prime')
block('THEOREM 10     /     VERIFIED IN LEAN 4     /     PRIME p',[
    'L(2p) = 2^{⌈log_{2}(p+1)⌉} p^{2}     for   p ≥ 17.'])
para('Multiply the square of the prime by the smallest power of two greater than the prime. The table gives all six smaller cases and the first three primes in the general rule.')
y-=4
c.setFillColor(pale)
c.roundRect(X,y-69,wide,69,4,fill=1,stroke=0)
for i,row in enumerate([['Prime',2,3,5,7,11,13,17,19,23],
    ['Width',4,6,10,14,22,26,34,38,46],
    ['Period','8','108','50','196','968','1,352','9,248','11,552','16,928']]):
    for j,v in enumerate(row):
        text(X+wide*(j+.5)/10,y-17-i*19,str(v),'SansB' if j==0 or i==2 else 'Sans',10.6,
             sea if j==0 or i==2 else ink,'center')
y-=83
para('The cutoff is sharp. At width 26 the general rule would predict 2,704, twice the actual least period. Theorem 9 applies to $p≥29$ by page 27. Page 30 extends its binary argument to $17,19,23$.')
sub('Why one height can settle the problem')
para('For $p≥5$, page 25 gives exponent two at $p$ and the binary exponent is at least one. Write $k≥1$. We claim that $2^{k}p^{2}$ is a period exactly when')
eq('τ(2p,2^{k}p) = 2(p+1).')
para('The amplification test on page 11 needs the complementary heights $1,p,p^{2}$. The first follows from the width-two construction, and the last from stabilization since $p>4$. The middle height gives the displayed equality by the plane maximum. Thus if the equality holds at one level and fails at the preceding level, that level gives the least period.')
sub('Widths four and six')
para('Width four follows from the binary rule. Skotnica [1, p. 4] conjectured $L(6)=108$. Henriksson [4, Theorem 8] gave a computer-assisted proof. Our Lean proof uses the following obstruction. Twelve points at height 18 would include two with the same image in the plane modulo three. In the binary plane choose two parallel lines covering the plane and placing those two indices together. Each line can carry at most six indices because its projection to the 3 by 9 torus must be a cap.')
para('Both lines would have to carry six. But a six-point cap on that torus has six distinct images modulo three. The resulting impossibility excludes both binary exponent one and ternary exponent two. Configurations at heights 12 and 36 and the general upper bound at three give exponents two and three respectively. Thus $L(6)=2^{2}3^{3}$.',11.4,16)
reference('TorusFiveTwice.lean','Lean proof   /   Torus.twice_prime_iff and Torus.twice_prime_least')
done()

page(29,'Theorem 10    /    The small cases','26   Four exceptional odd primes')
para('For $p=5,7,11,13$, explicit configurations attain the equality on page 28 at binary levels $k=1,2,3,3$, respectively. Lean verifies all four configurations. The diagram shows the first, which already reaches the lower bound on $k$.')
y-=12
top=y
pts10={(0,1),(0,0),(2,7),(6,7),(6,8),(4,6),(1,5),(5,8),(5,9),(7,0),(9,9),(1,6)}
for i in range(10):
    text(X+9,top-12.5*i-3,str(i),'Sans',8.4,gray,'center')
    for j in range(10):
        x0=X+24+12.5*j
        if not i: text(x0,top+9,str(j),'Sans',8.4,gray,'center')
        hot=(i,j) in pts10
        c.setFillColor(sea if hot else line)
        c.circle(x0,top-12.5*i,3.55 if hot else 1.3,fill=1,stroke=0)
y=top-6
para('**A 12-point cap on the 10 by 10 torus.** Rows and columns start at zero. No three of the marked points belong to a translate of a cyclic subgroup. The equality $τ(10,10)=12$ proves that 50 is a period. Page 12 forces 50 to divide every period, giving $L(10)=50$.',11.5,16.3,offset=170)
y=min(y,top-128)
para('A 12-point cap at this size already appears in Z. Stępień and L. Szymaszkiewicz, Arcs in $ℤ_{2p}^{2}$, Journal of Combinatorial Optimization 35 (2018), 341–349, Figure 2. The diagram above uses the coordinates checked directly in TorusFiveBinary10.lean.',11.1,15.4,8,color=soft)
c.linkURL('https://link.springer.com/article/10.1007/s10878-017-0171-8#Fig2',(X,y+7,W-X,y+54),relative=0)
sub('Width 14')
para('Stępień [3, Theorem 2.4] excludes equality on the square grid at primes from seven on. Our independent check at seven uses the four classes of points modulo two. For a 16-point cap, every two classes together would project to an eight-point arc over the field of seven elements. The classes therefore have size four. Fixing four reference points in one class leaves five possibilities for another in projective coordinates. Lean checks that three classes compatible with the reference class cannot all be compatible with one another.')
sub('Widths 22 and 26')
para('Suppose that $k=2$ works. Each binary row projects to a plane oval, say $A$ and $B$. Call a point private if it belongs to exactly one oval. Turning the partition by the first label bit gives two more ovals contained in $A∪B$. An oval different from both could contain at most four points from each by Appendix B. Thus all private labels have the same first bit.')
para('A shared point has a label to itself in each row. With no shared point, the argument repeats at the next bit. With three or more shared points the remaining labels force a single arc of private points larger than the plane bound. This leaves one or two shared points. In one row, join two private points when their line meets the other oval. The two endpoints must have different second bits, so both resulting graphs must be two-colourable. The next page describes the finite obstruction.',11.4,16)
reference('graph-work/twice-prime.md','Proof guide   /   Small constructions, ovals and colourings')
done()

page(30,'Theorem 10    /    Incidence checks','27   Why the rule starts at seventeen')
sub('Two possible families of ovals')
para('For distinct ovals $A,B$ with a common point, move that point to infinity. In the coordinates of Appendix A the other points of $A$ become $(1,t,t^{2})$. The other points of $B$ have one of two forms as $u$ ranges over the field of $p$ elements.')
eq('(1,u,au^{2}+bu+d),    a≠0,            or            (u,1,a+bu+du^{2}),    d≠0.')
para('For $p=11,13$, Lean checks both families for every parameter triple. Each admissible case yields at least two further shared points, or an odd cycle of length three or five in one of the graphs on page 29. The former contradicts the bound of two shared points. The latter makes a two-colouring impossible. Thus $k=2$ fails, proving minimality at $k=3$.')
sub('An implication at every digit')
para('At $p=17,19,23$ assume the two ovals differ. Remove the common points. Suppose the private labels agree through some number of binary digits, starting at zero. At the next bit the incidence constraint has a simple form.')
block('THE FORCING RULE     /     APPLY IN BOTH ORDERS',[
    'x,y ∈ A,    z ∈ B,    x,y,z  private and collinear,    x≠y,',
    'd(x)=d(y)     ⇒     d(z)=d(x).'])
para('Indeed, if the third bit differed then the tilt by that bit would put the three points in a single part. Its plane points would have to form an arc. This argument also applies to the repeated groups on page 27.')
para('With at most one common point, the averaging proof with loss one suffices. With at least two common points, normalize a second common point. This sets $d=0$ in the first family and $b=1-a-d$ in the second, where $d$ here denotes the parameter in the displayed coordinates. Lean checks the two implications for every admissible parameter pair by following the certificates. It verifies incidence, forced bits and both choices at each split. A branch ends at a contradiction or at agreement of all private bits.',11.4,16)
para('Induction gives agreement through the full binary height. The private points would then form an arc of size at least $2(p+1-4)>p+1$. The ovals must coincide, completing the binary case of Theorem 9. Taking $a=1$ gives Theorem 10. For instance, at $p=17$ the smallest power of two at least 18 is 32. Hence $L(34)=32 × 17^{2}=9,248$.')
reference('graph-work/regenerate.mjs','Reproducibility   /   Regenerate all ten certificate tables')
reference('TorusFiveRepeatFixed.lean','Lean proof   /   Repeated binary rows and private digits')
done()

page(31,'Theorem 11    /    Prime powers','28   The cost of one additional prime factor')
block('THEOREM 11     /     VERIFIED IN LEAN 4     /     PRIME p  AND  a ≥ 1',[
    'L(p^{a+1}) = p^{d} L(p^{a}),       1 ≤ d ≤ 3.'])
para('At two the factor is always four. For every prime, write $L(p^{a})=p^{h_{a}}$. The theorem bounds the change in this exponent when one more digit is allowed. The following proof uses the graph description underlying pages 16 and 22.')
sub('Remove a digit')
para('For $b≥a$, the condition $h_{a}≤b$ is equivalent to the existence of an integer function $z$ respecting congruences modulo every power of $p$, such that the points $(x,pz(x))$ for $0≤x<p^{a}$ form a cap at height $p^{b}$. A full cap gives such representatives. Conversely, use two copies of the graph with vertical offsets zero and one. A triple in both copies has an equal-label pair and a cross-label difference that is a unit. The congruence property excludes collinearity as on page 25.')
para('Take an optimal graph for $a+1$. Restrict to one residue class modulo $p$ horizontally. Subtract the common residue from $z$ and divide horizontal and vertical differences by $p$. A line after division would lift to a line before division. We have a graph at width $p^{a}$ and height exponent $h_{a+1}-1$, so $h_{a+1}≥h_{a}+1$.')
sub('Add a digit')
para('Start with an optimal graph at width $p^{a}$. Write $x=i+pu$ with $0≤i<p$. For odd $p$ form the new function')
eq('w(i+pu) = (i^{2} mod p) + pi + p^{3} z(u).')
para('Three different low digits reduce to a parabola after cancelling the common vertical factor $p$. Three equal digits reduce to the old graph by division. With exactly two equal digits, their internal difference gains at least two powers of $p$ vertically relative to its horizontal order. The external difference gains at most one. These orders exclude a common line. The height exponent has increased by three, which proves the other inequality.',11.5,16.3)
sub('What the step bound leaves open')
para('For $a=4$ the step bound gives $p^{9}$ or $p^{10}$ at odd primes other than five. At five it also permits $5^{11}$. The argument summarized on page 35 settles $p=3$, giving 59,049. It also settles width 243. For larger powers of three, the construction and lower bound can disagree.',11.4,16)
reference('graph-work/power-step.md','Proof guide   /   The graph criterion and growth at prime powers')
done()

# Additional results in v1.6.0. Source paths are relative to its root.
def review_sources(labels):
    global y
    if y<115: raise ValueError(f'Page {c.getPageNumber()} needs more room for source references')
    rule(X,107,W-X)
    text(X,90,'SOURCE GUIDE     /     FILES IN v1.6.0','SansB',9,sea)
    for i, label in enumerate(labels):
        text(X,75-13*i,label,'Sans',min(9.4, 9.4*wide/max(1,pdfmetrics.stringWidth(label,'Sans',9.4))),soft)

page(32,'Additional results    /    Guide','29   The first full height and the least period')
para('For a width $m>1$ let $F(m)$ be the first height at which a cap has $2m$ points. At a prime power, Skotnica [1, Theorem 4] shows that this height is a period. A smaller period would give the maximum earlier. Thus $L(m)=F(m)$ for prime powers. The equality can fail at other widths.')
block('FULL HEIGHTS     /     N A POSITIVE POWER OF TWO',[
    'τ(3N,n)=6N     ⇔     9N^{2} ∣ n   or   (27N^{2}/2) ∣ n.'])
para('The first full height is $9N^{2}$. The indicator of full size has least period $27N^{2}$. To identify the period of the actual maximum one must still control all heights at which fewer points fit.')
sub('Four cases where that last step is proved')
heads=['Width','First full height','Another full height','Least period']
cols=[X+14,X+133,X+295,W-X-14]
c.setFillColor(pale)
c.roundRect(X,y-28,wide,28,4,fill=1,stroke=0)
for i,l in enumerate(heads):
    text(cols[i],y-18,l,'SansB',10,sea,'left' if i==0 else 'right')
y-=28
for row in [('6','36','54','108'),('12','144','216','432'),('24','576','864','1,728'),('48','2,304','3,456','6,912')]:
    y-=24
    for i,l in enumerate(row):
        text(cols[i],y+6,l,'Bold' if i==3 else 'Body',12,ink,'left' if i==0 else 'right')
    rule(X,y,W-X,sw=.35)
y-=15
para('The first row appears in Henriksson [4, Theorem 8]. At width 12, 24 points fit at height 144 but fail at 72. At width 48, the remaining equality reduces to a question about extending configurations from a width of 16. The proof checks a finite family of possibilities in Lean.')
sub('Why one full configuration cannot decide the period')
para('In fact, for any fixed positive integer $k$, the fraction of widths up to $N$ such that $L(m)≤F(m)^{k}$ tends to zero as $N$ grows. Thus even a precise formula for the first successful height would leave a large gap for typical widths. Page 34 explains the related polynomial bound in the width itself.')
para('The next pages give statements and proof outlines. The repository includes the formal arguments. The literature guide distinguishes the results of earlier papers from the claims being submitted for review.',11.4,16)
review_sources(['docs/notes/three-heights.md      ·      docs/notes/width-twelve.md      ·      docs/notes/width-twenty-four.md','docs/notes/chain-grid.md      ·      docs/literature.md'])
done()

page(33,'Additional results    /    Prime factors','30   A formula for large products of two primes')
para('Take primes $q≤p$. Write $c(q,p)$ for the smallest integer $j$ such that $q^{j}≥p+1$. The numerical cutoff below applies to the product. It is a sufficient condition, and several parts of the rule hold at much smaller widths.')
block('PRODUCT THEOREM     /     qp ≥ 6,400,000,000',[
    'q=p   ⇒   L(qp) = q^{5}',
    'q=2   ⇒   L(qp) = 2^{c(2,p)}p^{2}',
    '2<q<p<2q   ⇒   L(qp) = (qp)^{3}',
    '2<q,   p>2q    ⇒   L(qp) = q^{1+c(q,p)}p^{2}'])
sub('Where the cutoff enters')
para('Odd squares and the case $q=2$ follow from the earlier theorems. For odd primes $40,000≤q<p$, the separate large-prime theorem gives both branches. In the closer range $p+1≤2q≤q^{2}$, so $c(q,p)=2$. In that range the larger prime contributes its cube.')
para('If $q<40,000$, then $4q^{2}<6,400,000,000≤qp$, so $p>4q$. For $q≥25$ the separated-primes theorem applies. For $q<25$ the size assumption implies $p≥12q+4$, where the mixed-width formula on page 26 applies.')
sub('When a binary factor grows')
para('For $N=2^{a}$ with $a≥1$ and prime $p≥17$, the exact exponent of two in $L(Np)$ is $b=2a-2+c(2,p)$. For $p≥19$ and $2N≤p^{2}$ the odd part is also determined.')
eq('L(Np)=2^{b}p^{2}   if   2N<p,       L(Np)=2^{b}p^{3}   if   p<2N≤p^{2}.')
para('For example $N=16$ and $p=31$ give $2N=32$. Crossing this threshold introduces another factor of 31. The least period at width 496 is $2^{11}·31^{3}=61,011,968$.')
sub('What happens below the cutoff?')
para('The four branches do not give a universal rule at small primes. At width 26 the binary expression would give $16·13^{2}=2,704$. Theorem 10 gives the actual value of 1,352. At width 34 the binary expression works and gives $32·17^{2}=9,248$.')
review_sources(['docs/notes/products.md      ·      docs/notes/two-large-primes.md      ·      docs/notes/transition.md','proofs/Factors/TorusFiveOrbitAll.lean      ·      proofs/Factors/TorusFiveResetPeriod.lean'])
done()

page(34,'Additional results    /    Distribution','31   Why fixed polynomial bounds usually fail')
para('At every odd prime $p$ the least period is $p^{2}$ by Misiak et al. [7, Theorem 1.2]. Even so, any fixed polynomial bound on the least period captures a vanishing fraction of all widths.')
block('DENSITY THEOREM     /     FIXED POSITIVE INTEGERS C, K',[
    '(1/N) · # { 2 ≤ m ≤ N  with  L(m) ≤ C m^{K} }    →    0.'])
sub('One large prime can force many factors')
para('Let distinct odd primes $q,p$ divide $m$ exactly once, with $p≥12q+4$. By the mixed-width formula and coprime divisibility, $q^{c(q,p)}$ divides $L(m)$. This factor exceeds $p$. With $r$ such smaller primes, the factors are pairwise coprime, so $p^{r}≤L(m)$.')
sub('Counting the exceptional widths')
para('It suffices to treat $C=1$, since $Cm^{K}≤m^{K+1}$ once $m≥C$. Fix an integer $D≥2$ and set $r=8KD$. The proof bounds the number of exceptions by $4N/D$ for all sufficiently large $N$.')
para('**1.** At most $N/D$ integers have a square divisor $d^{2}$ with $d>D$, by summing $N/d^{2}$. Discard these. Any prime divisor above $D$ now occurs just once.')
para('**2.** Choose a fixed finite set of odd primes above $D$ with a sufficiently large sum of reciprocals. The second-moment bound for the number of these primes dividing an integer removes at most $N/D$ more integers with fewer than $r$ such factors.')
para('**3.** If $L(m)≤m^{K}$, every sufficiently large prime factor $p$ now satisfies $p^{r}≤N^{K}$. Smaller primes satisfy this too once $N$ is large. Let $Y$ be the greatest integer with $Y^{r}≤N^{K}$. For the set $T$ of remaining integers at least $√N$, comparison of prime valuations shows that the product of their $Y$th powers divides $(Y!)^{4N}$.')
para('It follows that $r|T|≤8KN$. Including the integers below $√N$ costs at most $2N/D$ in total at this step. Letting $D$ grow proves the claim.',11.4,16)
sub('What this leaves possible')
para('There may be infinitely many widths satisfying the bound. The limit concerns their proportion. A short arithmetic expression for the period would have to allow the exponent of the width to grow.')
review_sources(['docs/notes/typical-widths.md      ·      docs/notes/first-height.md      ·      docs/notes/surge.md','proofs/Factors/TorusFiveDensityPeriod.lean      ·      proofs/Factors/TorusFiveFirstGap.lean'])
done()

page(35,'Additional results    /    Powers of three','32   The next two powers of three')
para('Write $L(3^{a})=3^{h(a)}$. At a proposed exponent $b≥a$, attainment of full size is equivalent to the existence of a graph of points $(x,3z(x))$ with no collinear triple. Here $0≤x<3^{a}$ and $z$ respects agreement modulo powers of three. The two-digit extension gives $h(a+2)≤h(a)+5$.')
block('TERNARY PERIODS     /     a ≥ 4',[
    '2a+2 ≤ h(a) ≤ ⌊5a/2⌋,',
    'L(81)=59,049,                  L(243)=531,441.'])
para('By the prime-power result on page 32, the first full height is the least period. The constructions attain the heights above. The matching lower bounds exclude $3^{9}$ at width 81 and $3^{11}$ at width 243.',11.3,15.3)
sub('Why the smaller exponents fail')
para('**Width 81.** At exponent nine, inputs and outputs are grouped according to their lowest ternary digits. For each point, partners using one direction consume a limited supply of lines. Looking several digits ahead gives a lower bound on the supply a group would need. Lean proves that the two lowest output digits are constant. The remaining possibilities reduce to five cases and each violates a direction bound.')
para('**Width 243.** Exponent eleven would require a graph with 243 inputs. In the nine classes modulo nine, eight classes must share one output modulo 27. The other class must differ already modulo nine. In particular two groups of 81 inputs contain no exceptional class.')
para('Inside an ordinary group the proof follows two line capacities. A finite comparison shows that at least one must lie outside the following set of integer intervals.')
eq('[0,9]  ∪  [16,18]  ∪  [25,27]')
para('The actual capacities give a contradiction. Each exterior class of 27 inputs contributes either all 27 or none to a given direction. Starting at 81, subtracting these charges and dividing by three leaves only 27, 18, 9 or 0. Both capacities must therefore be in the forbidden range.')
sub('Larger widths')
para('The intervals also cover the rounded capacities when the starting value is between 75 and 81. This tolerance lets the argument pass to groups inside a larger graph. The induction excludes exponent $2a+1$ at every $a≥4$.',11.4,16)
review_sources(['docs/notes/ternary-four.md      ·      docs/notes/ternary-five.md      ·      docs/notes/ternary-six.md','TorusFiveWingExact.lean      ·      TorusFiveArborLoneCount.lean      ·      TorusFiveArborNineTimes.lean'])
done()

page(36,'Additional results    /    Structure','33   When a full cap splits into two sheets')
para('Use the fixed representatives of the grid points. A tilted column selects points satisfying $X=tY+c$ modulo $m$. Call a set a sheet if each tilted column selects exactly one point, for every choice of $t$ and $c$. A sheet has $m$ points. A full cap has exactly two points on each tilted column.')
block('SPLITTING THEOREM     /     EVERY POSITIVE HEIGHT',[
    'Every full cap at width m splits into two sheets',
    '⇔   m has at most two distinct prime factors.'])
sub('Why three prime factors matter')
para('The proof for two prime powers uses the Chinese remainder theorem to separate the choices of column rule on the two components. With three prime factors there can be an odd cycle of points that must alternate between the two sheets. At width 30 and height 202,500 a checked cap of 60 points contains this cycle.')
eq('(0,49530),   (0,90756),   (6,161275),   (16,135630),   (21,59401)',12.2)
para('In this order, the tilted columns shared by successive pairs, including the last and first, are given modulo 30 by')
eq('X=0,      X=24Y+6,      X=2Y+16,      X=5Y+16,      X=21Y.')
para('Each pair must lie in opposite sheets. The cycle has length five, so no such split exists. Lean checks the cap as well as the cycle. Separate constructions cover every width with three or more distinct prime factors.')
para('**Earlier counting arguments.** For lists, Short and Barrett (2010, Theorem 2) give the subtraction argument for two distinct primes. Baumeler, Feix and Wolf (2014, Figure 3) give a three-factor obstruction. The torus proof must also treat higher prime powers and realize the obstruction by a cap.',10.8,14,6)
sub('Completing counts with missing points')
para('Let $k≥2$. Consider lists of at most $mk$ points, allowing repetitions. Require that every rule $X=u(Y)$ modulo $m$ select at most $k$ entries, where $u$ preserves congruences modulo every divisor of $m$. A completion fills the list to $mk$ so all these tests give equality.')
para('Every such list with at most $d$ missing entries has a completion exactly when $d+2<p+q$ for every pair of distinct prime divisors $p,q$ of $m$. The added entries may be virtual. Collinearity of triples is a separate constraint, so this counting theorem alone cannot settle the period.')
review_sources(['docs/notes/two-axes.md      ·      docs/notes/repair-criterion.md      ·      docs/counting-precedents.md','TorusFiveArborDoubleLaw.lean      ·      TorusFiveArborDoubleFail.lean      ·      TorusFiveArborBellFinal.lean'])
done()

page(37,'Additional results    /    Open problem','34   What remains at width 729')
para('At the sixth power of three the interval on page 35 contains two exponents. An exact last-digit test describes the two possibilities. The initial digits are still unknown.')
block('OPEN CASE     /     TWO POSSIBLE LEAST PERIODS',[
    '3^{14}=4,782,969           or           3^{15}=14,348,907'])
sub('An exact test for each proposed prefix')
para('At the smaller candidate height, fix the first twelve digits of $z(x)$ for $0≤x<729$. Because the points are $(x,3z(x))$, one digit of $z$ remains. Require agreement modulo powers of three to be preserved. Group inputs with the same residue modulo 243 and the same twelve output digits into bundles.')
para('First check which triples at the previous height are permanently collinear. Then inspect the projected lines')
eq('z(x)-3^{7}Sx ≡ C     (mod 3^{12}).')
para('A line is external to a bundle when it meets another input class modulo 243. A bundle of three must see no external line. A pair must miss some external slope modulo three.')
para('For each bundle on an external line introduce one unknown, the mean of the last digits in the field of three elements. Lines through three different input classes impose affine equations and inequalities on these means. The same mean must work on every line through the bundle. The precise coefficients and the proof of sufficiency are in the source guide below.')
para('One passing prefix would prove the smaller value. The larger value requires excluding every prefix. The test allows a search over earlier digits and does not decide which answer holds.')
sub('Beyond 729')
para('If the smaller exponent works, adding two input digits at a time gives $h(6+2t)≤14+5t$ for all $t≥0$. The larger exponent would continue the pattern $h(a)=⌊5a/2⌋$ through six. Neither outcome by itself settles all powers of three or the interaction of different primes.')
para('At widths with several prime factors the difficulty is different. For example $L(2)L(29)=1,682$ whereas $L(58)=26,912$. Any general rule must explain the extra factor of sixteen.',11.4,16)
review_sources(['docs/notes/ternary-extension.md      ·      docs/notes/bundle-means.md      ·      docs/literature.md','proofs/Lifts/TorusFiveArborOrbitPeriod.lean      ·      TorusReview.lean      ·      docs/verification.md'])
done()

page(38,'Period tests    /    All widths','35   One bit at each height')
para('Fix $m>1$ and write $f(n)=τ(m,n)$. Replace each maximum by the answer to one question. Does the maximum increase when we multiply the height by each prime factor of the width, tried separately? Set $J(n)=1$ if every comparison succeeds and $J(n)=0$ otherwise.')
block('PERIOD EQUIVALENCE     /     n, T POSITIVE',[
    'J(n)=1   ⇔   f(n)<f(nq)   for every prime q ∣ m.',
    'J(n+T)=J(n)   for all n   ⇔   T is a period of f.'])
para('Take a period $U$ supported on the prime divisors of $m$, for example $P(m)$ on page 1. Let $R$ be the product of those distinct primes. The finite formula uses only heights dividing $U$.')
eq('L(m) = R · lcm { d ∣ U/R   with   J(d)=1 }.')
sub('Why the comparisons suffice')
para('For $q^{a} ∥ m$ put $r=m/q^{a}$. The projection bound on page 2 gives $f(n)≤q^{a}τ^{*}(r,n)$. Call a height saturated when at least one such bound is an equality. The saturation sequence itself has the same periods as $f$. In the reverse direction, one first passes to each smaller coprime width factor and recovers its periods by induction.')
para('Every unsaturated height $d$ supported on the primes of $m$ satisfies $dR ∣ U$. Among its unsaturated supported multiples choose a maximal one, $e$. Each $e · q$ is saturated. All projection bounds there are at least their old values and all old bounds strictly exceed $f(e)$. Thus $J(e)=1$. Conversely, saturation persists when multiplying by the witnessing prime, so $J=1$ implies absence of saturation.')
para('A period $T$ of $J$ must have strictly more factors of $q$ than $e$ does for each prime $q ∣ m$. Otherwise some $e+kT$ would be divisible by an arbitrarily high power of $q$, forcing saturation. Thus $eR ∣ T$. The converse uses the finite test below.')
para('Suppose $dR ∣ T$ for each such unsaturated $d$. For an unsaturated $n$ take $d=gcd(n,U)$. Then $gcd(n+T,U)=d$, since any extra prime $q$ would force $dq ∣ n$. The same argument applies to a backward shift among positive heights. Thus $T$ preserves saturation and is a period of $f$.',11.4,16)
sub('Width three')
para('With $U=9$ and $R=3$, the heights $1,3,9$ have maxima $2,4,6$. Both strict comparisons hold, giving $3 · lcm(1,3)=9$. At larger widths even evaluating a single bit can require difficult packing problems.',11.4,16)
review_sources(['docs/notes/orbit-ray-signal.md      ·      checks/numerical.txt      ·      proofs/Orbit','TorusFiveArborOrbitRaySignalReturns.lean      ·      TorusFiveArborOrbitRaySignalFront.lean'])
done()

page(39,'Mixed widths    /    Two candidate values','36   A test for a factor of two')
para('For the width $2qp$, take primes $q≥17$ and $p$. For nonnegative integers $a,b$ write $K=2^{a+1}$, $B=q^{b}$, $t=p+1$, $X=qt-K$ and $g=B-t$. Throughout the next two paragraphs assume')
eq('X>0,     g≥0,     10B≤11t,     p≥129(X+8q)+257.')
block('TWO POSSIBILITIES     /     C IS THE SMALLER ONE',[
    'C=p^{2}Kq^{b+2},                    L(2qp) ∈ { C, 2C }.'])
sub('A sufficient test for the smaller value')
para('For $q≥2^{100}$ the following inequality guarantees $L(2qp)=C$.')
eq('X ≤ (q-1)g + γ ⌊g/(q-1)⌋,         γ = 2(⌊(log_{2} q)/20⌋-1).')
para('No single fixed nonnegative integer $c$ can replace $γ$ to make the inequality necessary for $C$. Given $c$ and a positive integer $N$, one can choose a prime $q>N$, common powers $K,B$ and $N$ distinct primes $p>N$ satisfying the hypotheses. For every one of them $L(2qp)=C$ even though $X$ exceeds the right side with $c$ by more than $N$.')
para('The lower construction and the obstruction for the opposite value still leave a gap. The stronger proposal of order $log q · log log q$ in the research notes includes handwritten steps. Lean checks finite parts of that argument and the logarithmic theorem above.')
sub('Separate examples with three prime factors')
para('Here the width is $6p$ with a prime $p$. These examples use different hypotheses from the preceding test. At $p=19,709$ the general construction gives a period six times the least one.')
eq('L(118,254) = 2^{16} · 3^{11} · 19,709^{2} = 4,509,650,773,941,092,352.')
para('A larger example uses $p=4,783,279$. The proof establishes that the displayed value works for every height and divides every other period.')
eq('L(28,699,674) = 2^{24} · 3^{16} · 4,783,279^{2}.')
para('The table in the source guide records the full integers for fourteen exact results and the two candidate values at each of two further widths. The calculators reproduce the statements directly.',11.4,16)
review_sources(['docs/notes/orbit-ray-review.md      ·      docs/examples.md      ·      proofs/Orbit','TorusFiveArborOrbitRayEmberLimit.lean      ·      TorusFiveArborOrbitRayEmberUnbounded.lean'])
done()

page(40,'Width 729    /    Necessary conditions','37   Where the first change can occur')
para('Suppose the smaller candidate on page 37 works. In a feasible graph write the output as $3z(x)$ for $0≤x<729$. Read the base-three digits of $z(x)$ starting at the units place. A trit is one such digit. A group of $3^{j}$ inputs is a residue class modulo $3^{6-j}$.')
block('EXCLUSION     /     AT HEIGHT EXPONENT 14',[
    'The first five trits cannot all be constant across the 729 inputs.'])
para('If five trits agreed, color each input by its sixth trit. The counting argument first forces a group of three of one color. Restrictions on the projected lines through this group exhaust the possibilities. In the last case the required count is at least $3(3·11+6)+19=136$, while the capacity is only 135. The source guide gives the intermediate bounds.')
sub('Four common trits')
para('Now color by the fifth trit. One group of 27 must have a single color. Some fifth-trit value occurs at least 315 times. Additional assumptions sharpen this count, as the diagram shows.')
def minimum_bar(label, n):
    global y
    text(X,y-10,label,'Sans',10.7,ink)
    start=X+240
    length=185
    c.setFillColor(pale)
    c.rect(start,y-13,length,10,stroke=0,fill=1)
    c.setFillColor(sea)
    c.rect(start,y-13,length*n/729,10,stroke=0,fill=1)
    text(W-X,y-10,str(n)+' / 729','SansB',10.6,sea,'right')
    y-=23
minimum_bar('Four common trits',315)
minimum_bar('Also one group of 243 entirely of color A',675)
minimum_bar('Also a final trio constant at trit six inside it',711)
y-=5
para('The second and third counts concern color $A$. Each row adds a hypothesis. If a whole group of 243 has color $A$, then two exterior inputs of color $A$ differ at trit six. In each of its three groups of 81, the count of each sixth-trit value is at most 54 or at least 75.')
sub('A change at the very first trit')
para('In this different case, take two distinct rows of 243 sharing their first output trit. At least one of the two rows has a common four-trit prefix outside a single group of 27. That gives at least 216 matching entries. The proof uses the fact that simultaneous variation in two groups of 81 in each row would overfill one direction.')
para('These conditions still leave the first variation possible at positions one through five. Neither candidate period has been ruled out.',11.4,16)
review_sources(['docs/notes/branch-ray-frostline.md      ·      docs/notes/branch-ray-gate.md      ·      docs/notes/anchor-pair.md','docs/notes/branch-ray-harbor.md      ·      docs/notes/branch-ray-inlet.md      ·      docs/notes/branch-ray-isle.md'])
done()

page(41,'Implications    /    Review','38   Consequences of either answer')
para('At a prime power, the first height with all $2m$ points determines the period. At width 729 it would be enough to construct a suitable graph at height $3^{14}$, or prove that none exists. The answer would determine infinitely many other periods.')
block('TRANSFER     /     FOR EVERY PRIME q > 1458',[
    'L(729q) = L(729) · 3^{⌈log₃(q+1)⌉-1} · q^{2}.'])
para('For example $q=1459$ gives width 1,063,611. The two possible periods there are 7,422,251,705,505,081 and 22,266,755,116,515,243. In each case the same choice at 729 determines the answer.')
sub('If the smaller value works')
para('It would extend the pattern $L(m)=9m^{2}$ from 81 and 243 to 729. For every $k≥0$, adjoining pairs of input digits would give a period $3^{14+5k}$ at width $3^{6+2k}$. This is an upper bound on the least period at those larger widths.')
sub('If the larger value is necessary')
para('Every graph attaining the minimum exponent 12 at width 243 would have to use all its final directions. A missing direction would already allow the smaller construction at 729. In addition, at any width $n$ divisible by $3^{6}$ but not $3^{7}$, every period $M$ would satisfy $27n^{2} ∣ 2M$.')
sub('A restriction for other primes')
para('For prime $p≥5$ and $a≥2$, suppose a feasible graph at width $p^{a}$ and height $p^{2a+1}$ has a common prefix of $a-1$ base-$p$ digits in its output after the factor $p$ is removed. Then digit $a$ takes at least three values. This result leaves the common prefix as an assumption.')
sub('How to check this version')
para('Start with TorusReview.lean and the theorem index. The verification guide describes the isolated source build, the kernel replay and the audit of axiom dependencies. The notes flag handwritten extensions. A simple formula based only on the arithmetic of the width remains open.',11.4,16)
review_sources(['docs/notes/why-729.md      ·      docs/theorems.md      ·      docs/verification.md      ·      proofs/Depth','TorusFiveArborDeltaSixMixed.lean      ·      TorusFiveArborDeltaSixFork.lean      ·      TorusFiveArborHorizonAll.lean'])
done()
c.save()
