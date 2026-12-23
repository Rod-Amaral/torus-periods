import TorusFiveArborCopiesLaw
namespace Torus.Projection.Box.Copies
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {g:κ→Finset ι} {S T:Finset κ} {V W:Finset ι} {i j l:κ}

def shade (r s:ℕ) (f:ι→Point) (x:ι):Point:=((f x).1%r,(f x).2%s)

theorem shade_line {x y z:ι}:
    Line r s (shade r s f x) (shade r s f y) (shade r s f z) ↔
    Line r s (f x) (f y) (f z):=by
  have P (i:ι):(shade r s f i).1 ≡ (f i).1 [ZMOD r]:=Int.emod_emod _ _
  have Q (i:ι):(shade r s f i).2 ≡ (f i).2 [ZMOD s]:=Int.emod_emod _ _
  exact ⟨line_congr (P x) (Q x) (P y) (Q y) (P z) (Q z),
    line_congr (P x).symm (Q x).symm (P y).symm (Q y).symm (P z).symm (Q z).symm⟩

theorem dup {A B C:Point} (L:A=B ∨ A=C ∨ B=C):Line r s A B C:=by
  rcases L with E|E|E
  · subst B
    exact ⟨0,1,C.1-A.1,C.2-A.2,by simp⟩
  · subst C
    exact ⟨1,0,B.1-A.1,B.2-A.2,by simp⟩
  subst C
  exact ⟨1,1,B.1-A.1,B.2-A.2,by simp⟩

variable [Fintype ι]

def fibre (r s:ℕ) (f:ι→Point) (c:Point):Finset ι:=univ.filter (fun x=>shade r s f x=c)

theorem mem_fibre {x:ι} {c:Point}:x∈fibre r s f c ↔ shade r s f x=c:=by simp [fibre]

theorem two (co:(r*s).Coprime (m*n)) (H:Cap (r*m) (s*n) f) (c d:Point):
    safe m n f (fibre r s f c∪fibre r s f d):=by
  intro x X y Y z Z A B C L
  simp only [mem_union,mem_fibre] at X Y Z
  apply H _ _ _ A B C
  exact (Torus.split co _ _ _).mpr ⟨shade_line.mp (dup (by grind)),L⟩

def support (r s:ℕ) (f:ι→Point):Finset Point:=univ.image (shade r s f)
def copies (r s m:ℕ) (f:ι→Point):Finset Point:=
  (support r s f).filter (fun c=>(fibre r s f c).card=m)

theorem full (co:(r*s).Coprime (m*n)) (H:Cap (r*m) (s*n) f):
    Family m n f (fibre r s f) (copies r s m f):=by
  refine ⟨fun _ I=>(mem_filter.mp I).2,?_,fun i _ j _ _=>two co H i j⟩
  intro i _ j _ N
  exact disjoint_left.mpr fun _ X Y=>N ((mem_fibre.mp X).symm.trans (mem_fibre.mp Y))

theorem common_bound (ha:0<a) (co:(r*s).Coprime p) (H:Cap (r*p^a) (s*p^b) f):
    (copies r s (p^a) f).card≤p^(b+1-heightIndex p a):=
  (full ((co.pow_right a).mul_right (co.pow_right b)) H).bound ha

#print axioms common_bound

end Torus.Projection.Box.Copies
