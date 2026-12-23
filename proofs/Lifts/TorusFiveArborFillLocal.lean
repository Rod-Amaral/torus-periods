import TorusFiveArborFillIsolate
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


theorem finish (R:Repairable m d) (hm:0<m) (A:Abundant m k d f V) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card≤d ∧ Supplied m k f V g U:=by
  have B:=bound_sum hm A.1
  obtain ⟨κ,g,U,W,H⟩:=R.complete hm A (b:=m*k-V.card) (by omega)
  exact ⟨κ,g,U,by rw [W]; exact Nat.sub_le_iff_le_add'.mpr A.2,H⟩

theorem on_line (R:Repairable m d) (hm:0<m) (A:Abundant m k d f V)
    (J:(pick m (fun y=>t*y+c) f V).card<k):
    ∃P,Hole m k f V P ∧ Pass m t c P :=by
  obtain ⟨κ,g,U,_,H⟩:=finish R hm A
  obtain ⟨i,I,X⟩:=H.short_iff.mp J
  exact ⟨g i,H.member I,X⟩

theorem left (hn:0<n) (co:m.Coprime n) (H:Abundant (m*n) k d f V) :
    Abundant m (n*k) d f V:=by
  exact ⟨fun t c=>bound_sum hn (H.1.reduce co t c),by rw [←mul_assoc];exact H.2⟩

theorem right (hm:0<m) (co:m.Coprime n) (H:Abundant (m*n) k d f V) :
    Abundant n (m*k) d f V:=by
  rw [mul_comm m] at H
  exact left hm co.symm H

theorem global (hm:0<m) (co:m.Coprime n) (H:Abundant (m*n) k d f V)
    (J:Hole n k f (pick m (fun y=>t*y+c) f V) P):
    Hole n (m*k) f V P:=by
  intro u l D
  have E:=J u l D
  rw [pick_comm] at E
  rw [mul_comm m] at H
  exact short hm (H.1.reduce co.symm u l) E

def Focus (n k:ℕ) (f:ι→Point) (V:Finset ι) (P:Point) (x y:ℤ) :=
  Hole n k f V P ∧ Pass n x y P ∧
  ∀Q,Hole n k f V Q → Pass n x y Q → Same n P Q

theorem focus (R:Repairable n d) (hn:0<n) (D:Room n d)
    (H:Abundant n k d f V) (J:V.card<n*k):
    ∃P x y, Focus n k f V P x y := by
  obtain ⟨P,G⟩:=R _ _ f V H J
  obtain ⟨κ,g,U,W,A⟩:=finish R hn H
  obtain ⟨x,y,L,T⟩:=A.isolated hn D W P
  exact ⟨P,x,y,G,L,T⟩

theorem restore (hm:0<m) (hn:0<n) (co:m.Coprime n) (R:Repairable n d)
    (H:Abundant (m*n) k d f V) (J:Focus n (m*k) f V P x y)
    (K:(pick m (fun h=>t*h+c) f (pick n (fun h=>x*h+y) f V)).card<k) :
    Hole n k f (pick m (fun h=>t*h+c) f V) P:=by
  rw [pick_comm] at K
  obtain ⟨Q,A,B⟩:=on_line R hn (H.reduce hm hn co t c) K
  have E:=J.2.2 _ (global hm co H A) B
  exact fun _ _ U=>A _ _ (U.move E)

end Torus.Projection.Energy.Fill
