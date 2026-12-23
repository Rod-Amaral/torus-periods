import TorusFiveArborOrbitRayPackWest
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}



variable (W:West q c r s a)

def West.point (i:Node q c r s):Point:=(i.2.1.val,(W.use (tone i)).val)

theorem West.propagate (W:West q c r s a)
    (L:Flat 2 (2^(a+width q):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (E:i.2.1=k.2.1) (A:d<a+width q)
    (H:(W.use (tone i)).val≡(W.use (tone j)).val [MOD 2^d]):
    (W.use (tone i)).val≡(W.use (tone k)).val [MOD 2^(d+1)]:=by
  have N:¬(W.point j).1≡(W.point i).1 [ZMOD (2:ℕ)]:=by
    intro G
    change (j.2.1.val:ℤ)≡i.2.1.val [ZMOD (2:ℕ)] at G
    have V:j.2.1.val≡i.2.1.val [MOD 2]:=by exact_mod_cast G
    exact D (Fin.ext (V.eq_of_lt_of_lt j.2.1.isLt i.2.1.isLt).symm)
  have S:(W.point k).1≡(W.point i).1 [ZMOD (2:ℕ)]:=by simp [West.point,E]
  have T:(W.point j).2≡(W.point i).2 [ZMOD (2^d:ℕ)]:=by
    unfold West.point
    dsimp only
    exact_mod_cast H.symm
  have U:=(Loom.boost A L N S T).symm
  simp only [West.point] at U
  exact_mod_cast U

end Torus.Duplex.Pack
