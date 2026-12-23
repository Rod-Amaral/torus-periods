import TorusFiveArborTallToll
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}


namespace Tall
open Torus.Shear
variable {f:ι→Point} {M N:ℕ} {S:Finset ι} {r:ℤ} {A B:Point}

def turn (r:ℤ) (f:ι→Point) (i:ι):Point:=((f i).2-r*(f i).1,(f i).2)

theorem turn_back {s x y l u v:ℤ} (T:r*s≡1 [ZMOD M])
    (D:x-r*y≡l*u [ZMOD M]) (K:x≡l*v [ZMOD M]):
    y≡l*((v-u)*s) [ZMOD M]:=by
  have E:r*y≡l*(v-u) [ZMOD M]:=by simpa only [sub_sub_cancel,mul_sub] using K.sub D
  have L: y*(r*s)≡l*((v-u)*s) [ZMOD M]:=by
    convert E.mul_right s using 1 <;>ring
  exact (by simpa using (T.mul_left y).symm.trans L)

theorem turn_cap {s:ℤ} (T:r*s≡1 [ZMOD M]) (D:M∣N) (C:Cap M N f):
    Cap M N (turn r f):=by
  intro i j k I J K L
  obtain ⟨l,w,u,v,A,B,Q,R⟩:=L
  simp only [turn,sub_sub_sub_comm,←mul_sub] at A B Q R
  exact C _ _ _ I J K ⟨l,w,(v-u)*s,v,
    turn_back T A (B.of_dvd (Int.ofNat_dvd.mpr D)),B,
    turn_back T Q (R.of_dvd (Int.ofNat_dvd.mpr D)),R⟩

theorem turn_graph (P:p.Prime)
    (Q:Follows p m (fun i=>(f i).2-r*(f i).1) (fun i=>(f i).1) E)
    (D:∀i∈E,∀j∈E,i≠j → ¬(p:ℤ)^m∣(f j).1-(f i).1):
    Graph p m (turn r f) E:=by
  intro i I j J K
  have M:¬(p:ℤ)^m∣(turn r f j).1-(turn r f i).1:=
    fun L=>D i I j J K (Q i I j J m le_rfl L)
  let _:Fact p.Prime:=⟨P⟩
  obtain ⟨l,L,B⟩:=Torus.Chain.order_below M
  refine ⟨l,L,B,?_⟩
  have Y:=Q i I j J l L.le B.1
  have W:=dvd_add B.1 (dvd_mul_of_dvd_right Y r)
  simp only [turn,sub_sub_sub_comm,←mul_sub,sub_add_cancel] at W
  exact W

end Tall

end Torus.Compression.Pivot.Majority.Rays.Fan
