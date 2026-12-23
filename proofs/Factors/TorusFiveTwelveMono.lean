import TorusFiveTwelveProfiles
import TorusFiveTwelveExtract

/-! A constant ternary residue spreads across all three graphs of the same parity. -/
namespace Torus.Twelve
open BinaryCases.Six
variable {B : Board} {r r' r'' : K} {s : Par} {z : K}

def Graph.form (A : Graph B r s) : Form := (A.t,A.b)
def Graph.mono (A : Graph B r s) (h : K) := ∀ x, B.z (A.idx x) = h

theorem Graph.on_hit (A : Graph B r s) {l : Form} {x : H} (hx : hit A.form l x) :
    B.on (A.idx x) s l.1 l.2 := ⟨A.par _,by rw [A.hor]; exact (A.eq x).trans hx⟩

theorem Graph.inj (A : Graph B r s) : Function.Injective A.idx :=
  Function.LeftInverse.injective A.hor

theorem Graph.diff (A : Graph B r s) (D : Graph B r' s) (ne : r ≠ r') (x y : H) :
    A.idx x ≠ D.idx y :=
  fun e => ne ((A.row x).symm.trans ((congrArg B.r e).trans (D.row y)))

theorem Graph.spread (A : Graph B r s) (D : Graph B r' s) (ne : r ≠ r')
    (h : A.mono z) : D.mono z := by
  intro y
  obtain ⟨l,cross,hD⟩ := reach A.form (B.X (D.idx y)) (B.Y (D.idx y))
  obtain ⟨x,v,neq,hx,hv⟩ := pair_if_cross A.form l cross
  by_contra bad
  exact B.avoid (A.inj.ne neq) (A.diff D ne x y) (A.diff D ne v y)
    (B.on_line (A.on_hit hx) (A.on_hit hv) ⟨D.par y,hD⟩)
    (mixed (Prod.ext ((A.row x).trans (A.row v).symm) ((h x).trans (h v).symm))
      (fun he => bad (he.trans (h x))))

def Board.high (T : Board) (i : I) : K := ↑((T.f i).2/3)

theorem Graph.no_third (A : Graph B r s) (D : Graph B r' s) (ne : r ≠ r')
    (ha : A.mono z) (hd : D.mono z) {x y : H} (neq : x ≠ y)
    (eq : B.high (A.idx x) = B.high (A.idx y)) {l : Form}
    (hx : hit A.form l x) (hy : hit A.form l y) (cross : crosses D.form l) : False := by
  obtain ⟨u,hu⟩ := cross
  apply B.avoid (A.inj.ne neq) (A.diff D ne x u) (A.diff D ne y u)
    (B.on_line (A.on_hit hx) (A.on_hit hy) (D.on_hit hu))
  apply restore ((ha y).trans (ha x).symm) ((hd u).trans (ha x).symm)
  rw [plane_det (by decide : Nat.Prime 3)]
  have he : xy 3 (shrink (B.f (A.idx x))) = xy 3 (shrink (B.f (A.idx y))) :=
    Prod.ext ((A.row x).trans (A.row y).symm) eq
  rw [he]
  simp [det]

theorem Graph.no_through (A : Graph B r s) (D : Graph B r' s) (E : Graph B r'' s)
    (nd : r ≠ r') (ne : r ≠ r'') (ha : A.mono z) (hd : D.mono z) (he : E.mono z)
    (h : through A.form D.form E.form) : False := by
  obtain ⟨x,y,neq,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => B.high (A.idx x))
    (by simp [H,K,ZMod.card])
  obtain ⟨l,hx,hy,cross⟩ := h x y neq
  exact cross.elim (A.no_third D nd ha hd neq eq hx hy) (A.no_third E ne ha he neq eq hx hy)

#print axioms Graph.spread
#print axioms Graph.no_through
end Torus.Twelve
