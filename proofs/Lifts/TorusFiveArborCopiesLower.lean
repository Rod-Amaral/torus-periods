import TorusFiveArborCopiesTotal
import TorusFiveArborTiltInheritCap
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

variable [Fintype ι]

theorem sides (co:(2*n).Coprime p) (H:Cap (p*2) (p^2*n) f)
    (J:Fintype.card ι=4*p):∃V W,Scene p n f V W ∧ V∪W=univ:=by
  have P:Cap (2*p) (n*p^2) f:=by rw [mul_comm 2,mul_comm n];exact H
  have F:=fromCap (by decide:0<2) co P (J.trans (by ring))
  let C:=fun t:ℤ=>pick 2 (fun _=>t) f univ
  have R (t:ℤ):(C t).card=p*2 ∧ safe p (p^2) f (C t):=by
    simpa only [C,zero_mul,zero_add] using F 0 t
  have G (i:ι) (t:ℤ):i∈C t ↔ (f i).1%2=t%2:=by
    simp only [C,pick,mem_filter,mem_univ,true_and]
    rfl
  refine ⟨C 0,C 1,⟨(co.mul_right (co.pow_right 2)).symm,H,(R 0).2,(R 1).2,
    (R 0).1,(R 1).1,fun i I=>(G i 0).mp I,?_⟩,?_⟩
  · apply disjoint_left.mpr
    intro i I Y
    have:=(G i 0).mp I
    have:=(G i 1).mp Y
    omega
  ext i
  simp only [mem_union,G,mem_univ,iff_true]
  omega

theorem sharpen (P:2<p) (T:Triangles p) (N:0<n) (B:n≤p+3) (D:n<2*p)
    (co:(2*n).Coprime p) (H:Cap (p*2) (p^2*n) f) (J:Fintype.card ι=4*p):
    3*p≤(support p (p^2) f).card:=by
  obtain ⟨V,W,G,K⟩:=sides co H J
  have:=G.total P K
  have:=G.ceiling N P T B D
  omega

theorem width58 (H:Cap 58 26912 f) (J:Fintype.card ι=116):
    87≤(support 29 841 f).card:=by
  let :Fact (Nat.Prime 29):=⟨by decide⟩
  exact sharpen (by decide) triangles29 (n:=32) (by decide) (by decide) (by decide)
    (by decide) H J

#print axioms sharpen
#print axioms width58

end Torus.Projection.Box.Copies.Secant
