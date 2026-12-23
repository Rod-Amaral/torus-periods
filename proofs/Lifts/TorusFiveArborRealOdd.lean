import TorusFiveArborRealSharp
import TorusFiveArborDoubleScan
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

theorem many_rows (hp:p.Prime) (D:2<(occupied p f V).card) :
    ∃u, Local p u ∧ 2<(pick p u f V).card:=by
  let S:=Fill.occupied p f V
  have K (z:ZMod p) (L:z∈S):∃i∈V,(↑(f i).2:ZMod p)=z:=mem_image.mp L
  let u:=fun y:ℤ=> if L:(y:ZMod p)∈S then (f (K _ L).choose).1 else 0
  have T:Local p u:=by
    intro m D x y E
    rcases (Nat.dvd_prime hp).mp D with M|M
    · subst m;simp [Int.modEq_iff_dvd]
    subst m
    have B:=(ZMod.intCast_eq_intCast_iff x y p).mpr E
    have Q:u x=u y:=by unfold u;rw [B]
    rw [Q]
  have Q:S⊆Fill.occupied p f (pick p u f V):=by
    intro z Z
    let i:=(K z Z).choose
    have J:i∈V ∧ (↑(f i).2:ZMod p)=z:=(K z Z).choose_spec
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨J.1,?_⟩,J.2⟩
    unfold u
    rw [J.2,dite_eq_left Z]
  exact ⟨u,T,lt_of_lt_of_le D ((card_le_card Q).trans card_image_le)⟩

def quad : ℕ→Point
  | 0=>(0,0)
  | 1=>(1,0)
  | 2=>(0,1)
  | _=>(1,2)

theorem odd_case (hp:p.Prime) (L:2<p) : Breach p p (p-1):=by
  by_cases Q:p=3
  · subst p
    have H:=Box.Cycle.certify (m:=3) (n:=3) (k:=4) (g:=quad) (by decide +kernel)
    exact ⟨Fin 4,inferInstance,_,H,by simp,many_rows hp (by decide +kernel)⟩
  have K:=tau_spec hp.pos hp.pos
  rw [Torus.plane p hp (by omega)] at K
  obtain ⟨f,H⟩:=K
  have J:=horizontal hp H
  rw [Fintype.card_fin] at J
  exact ⟨Fin (p+1),inferInstance,_,H,by rw [Fintype.card_fin];omega,many_rows hp (by omega)⟩

theorem edge_one (p:ℕ):edge p 1=p-1:=by
  simp [edge,Torus.Compression.Pivot.Majority.Rays.Fan.Offset.Pool.Full.Threshold.boundary]
  omega

theorem fails (hp:p.Prime) (ha:0<a) (H:2<p^a) :
    ∃n,0<n ∧ Breach (p^a) n (edge p a):=by
  by_cases D:a=1
  · subst a
    rw [pow_one] at H ⊢
    rw [edge_one]
    exact ⟨p,hp.pos,odd_case hp H⟩
  exact ⟨_,Nat.pow_pos hp.pos,sharp hp (by omega)⟩

end Genuine

end Torus.Projection.Energy.Fill
