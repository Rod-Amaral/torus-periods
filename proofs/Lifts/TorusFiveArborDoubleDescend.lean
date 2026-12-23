import TorusFiveArborDoubleDigit
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

theorem Axis.take (A:Axis ι) (D:0<A.depth) (x:ℤ) (u:A.Play):
    ∃v:A.next.Play,∀i,A.mark i=x →
      (A.hit u i ↔ A.key i=u.val x%A.p ∧ A.next.hit v i):=by
  let g:=fun t:ℤ=>u.val (x+A.p*t)/A.p
  have P:Local (A.next.p^A.next.depth) g:=by
    intro l V t s H
    obtain ⟨j,J,rfl⟩:=(Nat.dvd_prime_pow A.next.prime).mp V
    have R:A.p^(j+1)∣A.p^A.depth:=pow_dvd_pow _ (by
      change j≤A.depth-1 at J
      omega)
    exact ((peel_digit A.prime _ _ j).mp (u.property _ R _ _ (append_mod A.p j x H))).2
  refine ⟨⟨g,P⟩,fun i T=>?_⟩
  have X:x+A.p*(A.row i/A.p)=A.row i:=by rw [←T];exact Int.emod_add_mul_ediv _ _
  have K:u.val (A.row i)%A.p=u.val x%A.p:=
    u.property _ (dvd_pow_self _ D.ne') _ _ (show A.row i≡x [ZMOD A.p] by
      rw [←T,Axis.mark,Int.ModEq,Int.emod_emod])
  have E:=peel_digit A.prime (A.col i) (u.val (A.row i)) (A.depth-1)
  rw [Nat.sub_add_cancel D,K] at E
  rw [Axis.hit,E]
  simp only [Axis.key,Axis.hit,g,Axis.next,X]

theorem descend (A B:Axis ι) (S:Finset ι) (D:0<A.depth) (t:ℤ) (y:t%A.p=t)
    (u:A.next.Play):∃w:A.Play,∀v:B.Play,both A B S w v=both A.next B (part A S t) u v:=by
  obtain ⟨w,W⟩:=A.append D t u
  refine ⟨w,fun v=>?_⟩
  ext i
  simp only [mem,part,mem_filter,W,y]
  tauto

theorem Good.descend {t:ℤ} (H:Good A B S) (D:0<A.depth) (y:t%A.p=t):
    Good A.next B (part A S t):=by
  have K (u:A.next.Play):=TwoAxes.descend A B S D t y u
  constructor
  · intro u v
    obtain ⟨w,W⟩:=K u
    rw [←W]
    exact H.1 _ _
  rcases H.2 with J|J
  · left
    intro u v l
    obtain ⟨x,X⟩:=K u
    obtain ⟨y,Y⟩:=K v
    rw [←X,←Y,J x y l]
  right
  intro u v l
  obtain ⟨x,X⟩:=K l
  rw [TwoAxes.flip B A.next _ u,TwoAxes.flip B A.next _ v,←X,←X,
    TwoAxes.flip A B _ x u,TwoAxes.flip A B _ x v,J u v x]

#print axioms Good.descend

end Torus.Projection.Box.TwoAxes
