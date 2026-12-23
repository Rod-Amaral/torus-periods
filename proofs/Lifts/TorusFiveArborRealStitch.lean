import TorusFiveArborRealSlot
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

theorem Across.bound (hn:0<n) (co:m.Coprime n) (A:Across m n k f V):
    Bound (m*n) k f V:=by
  intro t c
  rw [pick_mul (u:=fun y=>t*y+c) (v:=fun y=>t*y+c) co (fun _=>.refl _) (fun _=>.refl _)]
  exact (A t c).safe hn (u:=fun y=>t*y+c) (fun _ _ _ _ Z=>(Z.mul_left _).add_right _)

theorem stitch (hm:0<m) (hn:0<n) (co:m.Coprime n)
    (A:Across m n k f V) (B:Pins m n k f V) : FullCount (m*n) k f V:=by
  have K:=Nat.mul_pos hm hn
  suffices U:∀d:ℕ,V.card+d=m*n*k → FullCount (m*n) k f V by
    exact U _ (Nat.add_sub_of_le (bound_sum K (A.bound hn co)))
  intro d J
  induction d generalizing ι with
  | zero=>
    refine ⟨Unit,fun _=>(0,0),∅,by simpa using J,?_⟩
    intro t c
    have X:=A.bound hn co t c
    have Y:=(short (t:=t) (c:=c) K (A.bound hn co)).mt (by omega)
    rw [show pick _ _ _ (∅:Finset Unit)=∅ from filter_empty _,card_empty]
    omega
  | succ d ih=>
    have H:Abundant (m*n) k (d+1) f V:=⟨A.bound hn co,J.ge⟩
    obtain ⟨P,x,y,L,G⟩:=slot hm co H A B (by omega)
    obtain ⟨κ,g,U,W,T⟩:=ih (across_step hm co H A L G) (pins_step B L G) (by rw [plus_card];omega)
    refine ⟨Option κ,extra g P,plus U,?_,?_⟩
    · rw [plus_card] at W ⊢
      omega
    intro t c
    have Z:=T t c
    rw [plus_pick] at Z ⊢
    omega

end Genuine

end Torus.Projection.Energy.Fill
