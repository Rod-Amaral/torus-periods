import TorusFiveArborMixAlign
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

variable [Fintype ι]

noncomputable def cell (m:ℕ) (f:ι→Point) (i:ι):Finset ι:=pick m (fun _=>(f i).1) f univ

theorem mem_cell (i:ι):i∈cell m f i:=mem_filter.mpr ⟨mem_univ _,Int.ModEq.refl _⟩

omit [Fact p.Prime] in
theorem narrow_cell (I:∀x∈S,e x∈cell m f i):Narrow m 1 (f ∘ e) S:=by
  refine ⟨{col m (f i)},by simp,fun x X=>mem_singleton.mpr ?_⟩
  exact (ZMod.intCast_eq_intCast_iff ..).mpr (mem_filter.mp (I x X)).2

structure Whole (p m n:ℕ) (f:ι→Point):Prop where
  co:(m*n).Coprime p
  cap:Cap (m*p) (n*p^2) f
  size:Fintype.card ι=2*(m*p)

theorem Whole.section_at (G:Whole p m n f) (M:0<m) (i:ι):
    (cell m f i).card=p*2 ∧ safe p (p^2) f (cell m f i):=by
  simpa only [cell,zero_mul,zero_add] using (fromCap M G.co G.cap G.size) 0 (f i).1

theorem Whole.one (G:Whole p m n f) (M:0<m) (P:2<p) (i:ι):
    ∃A,Curve f (cell m f i) (bottom p f i) A:=by
  have E:=G.section_at M i
  exact graph P E.2 E.1 ⟨i,mem_filter.mpr ⟨mem_cell _,rfl⟩⟩

theorem Whole.unique (G:Whole p m (q^b*s) f) (Q:q.Prime) (M:0<m*s) (D:q∣m*s)
    (P:Big (m*s) p) (L:Curve f (cell m f i) z A) (R:Curve f (cell m f j) z B):A=B:=by
  have E:0<m:=Nat.pos_of_mul_pos_right M
  have C:Cap (p*m) (p^2*(q^b*s)) f:=by rw [mul_comm p,mul_comm (p^2)];exact G.cap
  have K:Enough p (1*(m*s)) 0:=by simpa using enough P
  choose e I U₁ using L.get
  choose h J V₁ using R.get
  exact align (G.co.mul_right (G.co.pow_right 2)).symm C Q M D
    (L.arc (G.section_at E i).2) (R.arc (G.section_at E j).2) K
    (narrow_cell (S:=univ) (fun x _=>I x)) (narrow_cell (S:=univ) (fun x _=>J x))
    (by simp [ZMod.card]) (by simp [ZMod.card]) (fun x _=>U₁ x) (fun x _=>V₁ x)

#print axioms Whole.unique

end Torus.Projection.Box.Copies.Secant
