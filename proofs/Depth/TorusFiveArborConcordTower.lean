import TorusFiveArborConcordConflict
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Match.advance (M:Match p (a+1) (t+1) z i l)
    (odd:2<p) (H:Feasible p (a+2) (n+1) z) (li:l≠i)
    (small:k≤t+1) (le:k≤a) (tight:n<heightIndex p (a-k+1)+(t+2+k))
    (I₁:DecidedBy p (a+1) k (t+1) (child z i))
    (L:DecidedBy p (a+1) k (t+1) (child z l)):
    Match p (a+1) (t+2) z i l:=by
  obtain ⟨f,g,V⟩:=M.paint
  have B:=no_pocket odd (H.restrict i) le tight
  have C:=no_pocket odd (H.restrict l) le tight
  have R:=V.fixed H li B small I₁
  have T:=V.flip.fixed H li.symm C small L
  have E:f 0=g 0:=by
    by_contra D
    obtain ⟨r,N,W⟩:=V.empty H li (Ne.symm D) T
    exact B.reject (t:=t+1) (k:=0) rfl (fun x hx y hy=>W.same x hx y hy (R x hx) (R y hy))
      N (fun x hx=>W.clear x hx (R x hx)) (by intro j hj;omega)
  exact V.raise (fun x X y Y=>(R x X).trans (E.trans (T y Y).symm))

theorem Match.next (M:Match p (a+1) (t+1) z i l)
    (odd:2<p) (H:Feasible p (a+2) (n+2) z) (li:l≠i)
    (le:t≤a) (tight:n≤heightIndex p (a-t+1)+2*t)
    (I₁:Quiet p (a+1) (child z i)) (L:Quiet p (a+1) (child z l)):
    Match p (a+1) (t+2) z i l:=by
  apply M.advance odd H li (by omega:t≤t+1) le (by omega)
  · exact fun _ X _ Y G=>I₁.deep (Lip.sub H.lip i) X Y G
  exact fun _ X _ Y G=>L.deep (Lip.sub H.lip l) X Y G

theorem Match.tower (M:Match p (a+1) 1 z i l)
    (odd:2<p) (H:Feasible p (a+2) (n+2) z) (li:l≠i)
    (small:b≤a+1) (tight:∀t<b,n≤heightIndex p (a-t+1)+2*t)
    (I₁:Quiet p (a+1) (child z i)) (L:Quiet p (a+1) (child z l)):
    Match p (a+1) (b+1) z i l:=by
  induction b with
  | zero=>exact M
  | succ b ih=>
    exact (ih (by omega) (fun t u=>tight _ (by omega))).next odd H li (by omega)
      (tight b (by omega)) I₁ L
end Torus.Pencil.Arbor.Depth
