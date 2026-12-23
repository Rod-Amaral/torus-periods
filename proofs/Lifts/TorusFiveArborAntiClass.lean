import TorusFiveArborAntiExplicit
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

theorem classification (B:1<m) (P:(16*m^2+4)^4≤p):
    (Integral m p ↔ m.primeFactors.card=1) ∧ (Coherent m p ↔ m.primeFactors.card=1):=by
  have E:0<m:=by omega
  have K:=all_heights B (Mixing.explicit E P)
  have L:=card_pos.mpr (Nat.nonempty_primeFactors.mpr B)
  rwa [show m.primeFactors.card=1 ↔ m.primeFactors.card≤1 by omega]

theorem width78:
    ∃f:Opposite.Item 6 13→Point,Fintype.card (Opposite.Item 6 13)=156 ∧
      Cap 78 (6^32*169) f ∧ (support 13 169 f).card=155:=by
  let :Fact (Nat.Prime 13):=⟨by decide⟩
  obtain ⟨f,K,L⟩:=Opposite.example_cap (p:=13) (m:=6) (q:=2) (r:=3)
    (by decide) (by decide) (by decide) rfl (by decide)
  exact ⟨f,K.size,K.cap,L⟩

theorem needs_height [Fintype ι] (G:Whole p m (q^b*s) f)
    (Q:q.Prime) (M:0<m*s) (D:q∣m*s) (R:¬p∣(support p (p^2) f).card):
    p<(16*(m*s)^2+4)^4:=by
  by_contra! L
  apply R
  rw [(G.uniform Q M D (Mixing.explicit M L)).count]
  exact dvd_mul_right _ _

#print axioms classification
#print axioms width78
#print axioms needs_height

end Torus.Projection.Box.Copies.Secant
