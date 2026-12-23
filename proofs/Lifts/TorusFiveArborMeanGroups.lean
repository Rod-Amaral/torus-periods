import TorusFiveArborMeanRow
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

noncomputable def terms (p a d:ℕ) [Fact p.Prime] (z w:ℕ→ℤ) (x:ℕ) (S:ℤ) (c:ZMod p):
    Finset (ZMod p):=(members p a d z x).image (fun i=>c*digit p a d w S i)

def Fold (p a d:ℕ) [Fact p.Prime] (z w:ℕ→ℤ)
    (test:Finset (ZMod p)→Finset (ZMod p)→Finset (ZMod p)→Prop):Prop:=
  ∀x y o e:ℕ,∀S:ℤ,Row p a d z x y o e S →
    test (terms p a d z w x S (factor p e y o))
      (terms p a d z w y S (factor p e o x)) (terms p a d z w o S (factor p e x y))

omit [Fact p.Prime] in
theorem relabel (A:Same p a x u) (B:Same p a y v) (E:e≤a):
    Same p e x y ↔ Same p e u v:=by
  have U:Same p e x u:=(pow_dvd_pow _ E).trans A
  have V:Same p e y v:=(pow_dvd_pow _ E).trans B
  exact ⟨fun T=>U.symm.next (T.next V),fun T=>U.next (T.next V.symm)⟩

omit [Fact p.Prime] in
theorem Row.shift (D:Row p a d z x y o e S)
    (U:u∈members p a d z x) (V:v∈members p a d z y) (W:t∈members p a d z o):
    Row p a d z u v t e S:=by
  obtain ⟨X,A⟩:=member.mp U
  obtain ⟨Y,B⟩:=member.mp V
  obtain ⟨Z,C⟩:=member.mp W
  exact ⟨X,Y,Z,mt (relabel A.1 B.1 le_rfl).mpr D.xy,mt (relabel A.1 C.1 le_rfl).mpr D.xo,
    mt (relabel B.1 C.1 le_rfl).mpr D.yo,D.low,
    ⟨(relabel A.1 B.1 D.low.le).mp D.order.1,mt (relabel A.1 B.1 D.low).mpr D.order.2⟩,
    (relabel A.1 C.1 D.low.le).mp D.rest,
    (A.meet S).swap.next (D.first.next (B.meet S)),
    (A.meet S).swap.next (D.second.next (C.meet S))⟩

theorem grouped (P:Low p a d z w) (H:Across p a d w):Fold p a d z w Clear:=by
  intro x y o e S D _ A _ B _ C
  obtain ⟨u,U,rfl⟩:=mem_image.mp A
  obtain ⟨v,V,rfl⟩:=mem_image.mp B
  obtain ⟨t,W,rfl⟩:=mem_image.mp C
  have K:=((D.shift U V W).replace P).excludes H
  have X:=first_hold D.low (member.mp U).2.1
  have Y:=first_hold D.low (member.mp V).2.1
  have Z:=first_hold D.low (member.mp W).2.1
  unfold det factor at K
  unfold factor
  rw [X,Y,Z]
  exact K

theorem in_terms (X:x<p^(a+1)) (d:ℕ) (z w:ℕ→ℤ) (S:ℤ) (c:ZMod p):
    c*digit p a d w S x ∈ terms p a d z w x S c:=
  mem_image.mpr ⟨x,member.mpr ⟨X,self _ _ _ _ _⟩,rfl⟩

theorem outside_row (F:Fold p a d z w Clear) (D:Row p a d z x y o e S)
    (M:Meet p d (a+1+d) w S x y) (N:Meet p d (a+1+d) w S x o):False:=
  F _ _ _ _ _ D _ (in_terms D.left _ _ _ _ _) _ (in_terms D.mid _ _ _ _ _)
    _ (in_terms D.right _ _ _ _ _) (vanish_on M N e)

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
