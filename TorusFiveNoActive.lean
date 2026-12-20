import TorusFiveGridView
import TorusFiveGridForms

/-! Some entire input block must agree on two output digits. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T)

theorem safe (ht : Valid T) (act : P.allActive) : Safe P.grid := by
  constructor
  · rintro x y u v ⟨i,j,h,e⟩ f g
    exact ⟨i,j,h.trans f,e.trans g⟩
  intro x y z u v w s t a b c xy xz yz sn ex ey ez
  let V := P.view s t
  have A : 5 ≤ (V.col (x:K)).card := P.include_row ht act a ex
  have B : 5 ≤ (V.col (y:K)).card := P.include_row ht act b ey
  have C : 5 ≤ (V.col (z:K)).card := P.include_row ht act c ez
  obtain ⟨r,mr⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<5) A)
  obtain ⟨q,mq⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<5) B)
  obtain ⟨mr,er⟩ := mem_filter.mp mr
  obtain ⟨mq,eq⟩ := mem_filter.mp mq
  have law := V.rules ht (P.regular sn t) mr mq (by rw [er,eq];exact xy)
  have := law.three _ _ _ xy xz yz (by omega) (by omega) (by omega)
  omega

theorem no_allActive (ht : Valid T) (act : P.allActive) : False := by
  choose f w using fun i => encode (P.small ht act i) (P.clean ht i)
  choose x u nu pos using fun i => (w i).positions (P.clean ht i)
  let k := fun (i : K) (h e : ℤ) => x i+(e:K)*arm h*u i
  let F : Form := {
    X := fun i => rep (x i)
    R := fun i => rep (u i)
    Y := fun i h => P.ordinate i (k i h 1)
    unit := fun i => by rw [cast_rep];exact nu i
  }
  apply F.grid_forbidden (P.safe ht act) _ (P.fits ht act w)
  intro i h hh
  have E : P.F i (k i h 1) = center (f i) + h*radius (f i) := pos i h 1 hh (Or.inl rfl)
  constructor
  · simp [F,ordinate,show (5:K)=0 by decide,E]
  intro r hr
  refine ⟨i,k i h r,?_,?_⟩
  · let z := F.X i+r*arm h*F.R i
    have e : (z:K)=k i h r := by simp [z,F,k]
    obtain ⟨q,hq⟩ := five_dvd (z-rep (k i h r)) (by rw [Int.cast_sub,cast_rep,e,sub_self])
    exact Int.modEq_iff_dvd.mpr ⟨q,by change rep i+5*z-(rep i+5*rep (k i h r)) = _;omega⟩
  have eq : P.F i (k i h r)=P.F i (k i h 1) := (pos i h r hh hr).trans E.symm
  have left : P.ordinate i (k i h r)=P.ordinate i (k i h 1) := by
    rw [ordinate,ordinate,eq,P.agree ht act eq]
  rw [left]

#print axioms safe
#print axioms no_allActive
end Torus.Five.Profile.Board
