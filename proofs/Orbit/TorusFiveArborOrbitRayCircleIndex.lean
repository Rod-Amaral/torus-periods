import TorusFiveArborOrbitRayCirclePoints
namespace Torus.Duplex.Circle
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {n m k i j l a b:ℕ}

variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
local notation "L" => AlgebraicClosure (ZMod q)
local notation "emb" => algebraMap (ZMod q) (AlgebraicClosure (ZMod q))
variable {u v w t x y:ZMod q}

variable (R:Data q n)


theorem Data.exists_coord (x:K):
    ∃i:ℕ,0< i ∧ i<2*n ∧ R.c^i=R.point x:=by
  have N:=R.pos
  let _ : NeZero (2*n):=⟨by omega⟩
  obtain ⟨i,I,J⟩:=R.prim.eq_pow_of_pow_eq_one (R.cycle x)
  refine ⟨i,?_,I,J⟩
  by_contra! h
  exact R.off x (J.symm.trans (by rw [show i=0 by omega,pow_zero]))

def Data.coord (x:K):ℕ:=(R.exists_coord x).choose

theorem Data.coord_range (x:K):0<R.coord x ∧ R.coord x<2*n:=
  ⟨(R.exists_coord x).choose_spec.1,(R.exists_coord x).choose_spec.2.1⟩

theorem Data.coord_spec (x:K):R.c^R.coord x=R.point x:=
  (R.exists_coord x).choose_spec.2.2

theorem Data.coord_inj:Function.Injective R.coord:=by
  intro x y E
  apply R.inject
  rw [←R.coord_spec,←R.coord_spec,E]

theorem Data.coord_zero:R.coord 0=n:=by
  have N:=R.pos
  apply R.prim.pow_inj (R.coord_range 0).2 (by omega)
  rw [R.coord_spec,R.zero,R.middle]

theorem Data.coord_surj (I:0< i) (J:i<2*n):∃x:K,R.coord x= i:=by
  have N:=R.length
  let f:K→Fin q:=fun x=>⟨R.coord x-1,by have :=R.coord_range x;omega⟩
  have H:Function.Injective f:=by
    intro x y E
    apply R.coord_inj
    have V:R.coord x-1=R.coord y-1:=congrArg Fin.val E
    have :=R.coord_range x
    have :=R.coord_range y
    omega
  have S:Function.Surjective f:=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨H,by rw [ZMod.card,Fintype.card_fin]⟩).2
  obtain ⟨x,H⟩:=S ⟨i-1,by omega⟩
  have V:R.coord x-1= i-1:=congrArg Fin.val H
  have :=R.coord_range x
  exact ⟨x,by omega⟩

end
end Torus.Duplex.Circle
