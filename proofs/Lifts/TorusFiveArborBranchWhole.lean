import TorusFiveArborBranchScale
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Torus.Mirror Torus.Mirror.Spin Torus.TwoRows
variable {e h:ZMod p→ι}

open Torus.Mirror.Spin.Mixing
variable {S T:Finset (ZMod p)} {c₀ l₀:ℕ}

open Torus.Mirror.Spin.Mixing.Branch
variable [Fintype ι]

def Agree (p m:ℕ) [Fact p.Prime] (f:ι→Point):Prop:=
  ∀{i j:ι} {z:ZMod p} {A B:ZMod p→ZMod p},Curve f (cell m f i) z A →
    Curve f (cell m f j) z B → A=B

theorem Whole.combine (G:Whole p m n f) (M:0<m) (P:2<p) (K:Agree p m f):Uniform p f:=by
  intro i
  obtain ⟨A,L⟩:=G.one M P i
  refine ⟨A,L.poly,?_,?_⟩
  · intro x
    obtain ⟨l,_,V₁⟩:=L.get x
    exact ⟨l,mem_univ _,V₁⟩
  intro j _ Y
  obtain ⟨B,T⟩:=G.one M P j
  rw [Y] at T
  rw [K L T]
  exact T.lies _ (mem_cell j) Y

theorem common_cell (I:∀x,e x∈cell m f i):Branch.Common m (f ∘ e) univ:=by
  intro x _ y _
  have K (a:ZMod p):(f (e a)).1≡(f i).1 [ZMOD m]:=(mem_filter.mp (I a)).2
  exact (K x).trans (K y).symm

theorem Whole.branched (G:Whole p m n f) (M:0<m) (N:0<n)
    (P:Branch.high p (slots (budget m) m n)):Uniform p f:=by
  obtain ⟨V₁,k,X,Y,J⟩:=P
  apply G.combine M (by omega)
  intro i j z A B L R
  have C:Cap (p*m) (p^2*n) f:=by rw [mul_comm p,mul_comm (p^2)];exact G.cap
  choose e I U₁ using L.get
  choose h _ T₁ using R.get
  have E:=legal (S:=univ) (T:=univ) (G.co.mul_right (G.co.pow_right 2)).symm C
    (fun x _=>U₁ x) (fun x _=>T₁ x)
  exact direct (L.arc (G.section_at M i).2) (R.arc (G.section_at M j).2) M N V₁ X Y
    (common_cell I) E J

theorem Whole.digits (G:Whole p m n f) (M:0<m) (N:0<n)
    (P:(4*(slots (budget m) m n)^2+4)^4≤p):Uniform p f:=
  G.branched M N (high_of (slots_pos (show 0<budget m from Nat.succ_pos _) M n) P)

#print axioms Whole.digits

end Torus.Projection.Box.Copies.Secant
