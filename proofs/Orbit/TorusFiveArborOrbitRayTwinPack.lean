import TorusFiveArborOrbitRayTwinMake
namespace Torus.Near.Trit.Twin
open Digits Duplex Finset Ovals
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ} {I J:Type}
local notation "F" => ZMod 3


open Mix
theorem Panel.paint (R:Panel b t N) (K:2*t≤2^a):
    Paint 6 (2^a*3^(b+1)) t N:=by
  obtain ⟨f,s,e,w,H⟩:=R
  obtain ⟨u⟩:Nonempty ((Fin t × Fin 2) ↪ Fin (2^a)):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa [mul_comm] using K
  let g (i:Fin N):=pack 2 a (s i) (u (w i,e i)) 0
  have E {i j k:Fin N} (V:Flat 2 (2^a:ℕ) (g i) (g j) (g k)):May s e w i j k:=by
    intro X Y
    unfold g at V
    rw [←Y] at V
    exact u.injective (code Nat.prime_two le_rfl V X)
  have D {i j k:Fin N} (V:Flat 2 (2^a:ℕ) (g i) (g j) (g k))
      (W:Flat 3 (3^(b+1):ℕ) (f i) (f j) (f k)) (A:i≠j) (B:i≠k) (C:j≠k):w i≠w j:=
    fun R=> (H.2 _ _ _ A B C R (E V) (E V.rotate) (E V.rotate.rotate)).2 W.line
  have cop:Nat.Coprime 2 3:=by decide
  have co:(2*2^a).Coprime (3*3^(b+1)):=
    (cop.mul_left (cop.pow_left a)).mul_right ((cop.mul_left (cop.pow_left a)).pow_right _)
  have lift (i:Fin N):=glue co (g i) (f i)
  refine ⟨fun i=>Classical.choose (lift i),w,?_⟩
  intro i j k A B C L
  obtain ⟨ia,ib,ic,id⟩:=Classical.choose_spec (lift i)
  obtain ⟨ja,jb,jc,jd⟩:=Classical.choose_spec (lift j)
  obtain ⟨ka,kb,kc,kd⟩:=Classical.choose_spec (lift k)
  obtain ⟨L₁,L₂⟩:=(Torus.split co _ _ _).mp L
  have U:=flat (line_congr ia ib ja jb ka kb L₁)
  have V:=flat (line_congr ic id jc jd kc kd L₂)
  exact ⟨D U V A B C,(D U.rotate.rotate V.rotate.rotate B.symm C.symm A).symm,
    D U.rotate V.rotate C A.symm B.symm⟩

theorem transfer (X:0<r) (Y:0<s) (C:Nat.Coprime 6 (r*s))
    (H:3*tau r s≤10*3^b) (K:2*tau r s≤2^a):
    2*limit b (tau r s)≤tau (6*r) (2^a*3^(b+1)*s):=by
  have T:Nat.Coprime (6*(2^a*3^(b+1))) (r*s):=
    C.mul_left (((C.of_dvd_left (by decide:2∣6)).pow_left a).mul_left
      ((C.of_dvd_left (by decide:3∣6)).pow_left (b+1)))
  exact ((reach H).paint K).move (by decide) X Y T

end Torus.Near.Trit.Twin
