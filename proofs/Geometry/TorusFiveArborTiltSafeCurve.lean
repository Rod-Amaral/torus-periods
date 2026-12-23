import TorusFiveArborTiltSafe
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

variable {z:ZMod p}

noncomputable def piece (f:ι→Point) (W:Finset ι) (z:F):Finset ι:=
  W.filter fun i=>bottom p f i=z

omit [Fact p.Prime] in
theorem piece_pick (u:ℤ→ℤ) (z:F):
    pick m u f (piece f V z)=piece f (pick m u f V) z:=by
  ext i
  simp only [piece,pick,mem_filter]
  tauto

theorem safe.frame (odd:2<p) (H:safe p (p^2) f W) (size:W.card=p*2)
    (N:(piece f W z).Nonempty):Frame (first p f) (piece f W z):=by
  have E:=H.regular size
  have M:=H.mixed odd size
  refine ⟨?_,?_⟩
  · intro i hi j hj e
    obtain ⟨a,b⟩:=mem_filter.mp hi
    obtain ⟨c,d⟩:=mem_filter.mp hj
    exact Paired.inject E M a c e (b.trans d.symm)
  obtain ⟨i,hi⟩:=N
  obtain ⟨A,B⟩:=mem_filter.mp hi
  rw [ZMod.card,←B]
  exact (Paired.size E M).2 i A

theorem safe.curve (odd:2<p) (H:safe p (p^2) f W) (size:W.card=p*2)
    (N:(piece f W z).Nonempty):Parabolic (first p f) (top p f) (piece f W z):=by
  have J:=H.frame odd size N
  choose g G E using J.onto
  have T:Arc (Parabola.graph (top p f ∘ g)):=by
    let pt (i:ι):XY p:=(first p f i,top p f i)
    have cover (x:XY p) (h:x∈Parabola.graph (top p f ∘ g)):
        ∃i∈piece f W z,pt i=x:=by
      obtain ⟨a,_,rfl⟩:=mem_image.mp h
      exact ⟨_,G a,Prod.ext (E a) rfl⟩
    intro x hx y hy w hw xy xw yw
    obtain ⟨i,hi,rfl⟩:=cover x hx
    obtain ⟨j,hj,rfl⟩:=cover y hy
    obtain ⟨l,hl,rfl⟩:=cover w hw
    obtain ⟨I,U⟩:=mem_filter.mp hi
    obtain ⟨J,V⟩:=mem_filter.mp hj
    obtain ⟨L,Q⟩:=mem_filter.mp hl
    intro d
    apply H _ I _ J _ L (fun e=>xy (congrArg pt e)) (fun e=>xw (congrArg pt e))
      (fun e=>yw (congrArg pt e))
    apply Paired.restore (V.trans U.symm) (Q.trans U.symm)
    rw [plane_line (Tree.prime p)]
    exact sub_eq_zero.mp d
  obtain ⟨a,b,c,ne,L⟩:=Parabola.quadratic odd T
  refine ⟨J,a,b,c,ne,fun i hi=>?_⟩
  have R:g (first p f i)=i:=J.1 (G _) hi (E _)
  have K:=L (first p f i)
  rwa [Function.comp_apply,R] at K

#print axioms safe.curve

end Rigid

end Torus.Projection
