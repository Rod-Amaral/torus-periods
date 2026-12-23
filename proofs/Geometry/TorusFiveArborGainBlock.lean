import TorusFiveArborGainTest
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem encode (f:T→ℕ) (Q:types f c):∃x:Choice,shape x=f ∧ x.2.2=c:=by
  have E:∀a b:T,b=a ∨ b=a+1 ∨ b=a-1:=by decide
  have A:∀c:T,c+1≠c-1:=by decide
  have B:∀c:T,c-1≠c+1:=by decide
  rcases Q with ⟨V,⟨U,W⟩|⟨U,W⟩⟩|⟨V,⟨U,W⟩|⟨U,W⟩⟩|⟨V,⟨U,W⟩|⟨U,W⟩⟩
  · refine ⟨(0,true,c),?_,rfl⟩
    funext d
    rcases E c d with rfl|rfl|rfl <;> norm_num [shape,U,V,W,A,B]
  · refine ⟨(0,false,c),?_,rfl⟩
    funext d
    rcases E c d with rfl|rfl|rfl <;> norm_num [shape,U,V,W,A,B]
  · refine ⟨(1,true,c),?_,rfl⟩
    funext d
    rcases E c d with rfl|rfl|rfl <;> norm_num [shape,U,V,W,A,B]
  · refine ⟨(1,false,c),?_,rfl⟩
    funext d
    rcases E c d with rfl|rfl|rfl <;> norm_num [shape,U,V,W,A,B]
  · refine ⟨(2,true,c),?_,rfl⟩
    funext d
    rcases E c d with rfl|rfl|rfl <;> norm_num [shape,U,V,W,A,B]
  · refine ⟨(2,false,c),?_,rfl⟩
    funext d
    rcases E c d with rfl|rfl|rfl <;> norm_num [shape,U,V,W,A,B]


theorem blocks (f:T→T→ℕ) (g:T→T) (Q:∀i,types (f i) (g i)):blocked f g:=by
  choose x X W using fun i=>encode (f i) (Q i)
  have D:=testAll (x 0) (x 1) (x 2)
  have U:(fun i:T=>if i=0 then x 0 else if i=1 then x 1 else x 2)=x:=by
    funext i
    rcases cases3 i with rfl|rfl|rfl
    · simp
    · simp
    simp [show (2:T)≠0 by decide,show (2:T)≠1 by decide]
  unfold test3 at D
  rw [U] at D
  simpa only [X,W] using D

theorem noNarrow (H:Narrow b z):False:=by
  choose g V R W using fun i=>select (H.row i)
  have exactAt (i:T) {r:T} (N:r≠0):
      high z r=charge (counts z) i (g i) r+3*pile (child z i) (g i) r:=by
    obtain ⟨j,k,E,L⟩:=W i
    exact charge_exact H E L N
  have U (r:T) (N:r≠0):agree (counts z) g r:=by
    intro i
    have X:=exactAt i N
    have Y:=exactAt 0 N
    omega
  have P (r:T) (N:r≠0):possible (counts z) g r (high z r):=by
    intro i
    refine ⟨fun _ h=>charge_le H h r,?_⟩
    have X:=exactAt i N
    unfold counts at X ⊢
    rcases R i with D|D
    · rw [ite_eq_left D.1]
      omega
    rw [ite_eq_right D.1]
    have:=D.2 r N
    omega
  have B (r:T) (N:r≠0):high z r<10:=Nat.lt_succ_iff.mpr
    (peak_le (a:=2) H.good (by decide:0<3^3) 2 N)
  obtain ⟨E,I,J⟩:=blocks (counts z) g V (U 1 (by decide)) (U 2 (by decide))
    ⟨_,B 1 (by decide)⟩ (P 1 (by decide)) ⟨_,B 2 (by decide)⟩ (P 2 (by decide))
  rcases R 0 with D|D
  · apply D.2
    have X:=exactAt 0 (by decide:(1:T)≠0)
    have Y:=exactAt 0 (by decide:(2:T)≠0)
    dsimp only at I J
    constructor <;> omega
  exact D.1 E

#print axioms noNarrow

end Torus.Pencil.Trio.Gain
