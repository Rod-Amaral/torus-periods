import TorusFiveArborRepairColumn
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

theorem free (H:Lip p z)
    (Q:Avoids (lines 1 1 p a (a+(e+1)) (row z ρ)) φ):
    Feasible p a (a+(e+1+1)) (replace z ρ φ e):=by
  refine ⟨lip H _ _ _,?_⟩
  have K:=(avoidsLines.mp Q)
  have B (i:Fin (p^a)):(Rows.graph p a (replace z ρ φ e) i).1≡
      (add p (a+(e+1)) (row z ρ i) (φ i)).1 [ZMOD (p^a:ℕ)]:=by
    rw [Int.natCast_pow]
    exact level i (ρ i)
  have Y (i:Fin (p^a)):(Rows.graph p a (replace z ρ φ e) i).2≡
      (add p (a+(e+1)) (row z ρ i) (φ i)).2 [ZMOD (p^(a+(e+1)+1):ℕ)]:=by
    rw [heights]
  intro i hi j hj l hl ij il jl L
  let x:Fin (p^a):=⟨i,hi⟩
  let y:Fin (p^a):=⟨j,hj⟩
  let o:Fin (p^a):=⟨l,hl⟩
  have R:Line 1 1 (row z ρ x) (row z ρ y) (row z ρ o):=
    ⟨0,0,0,0,by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd],
      by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd]⟩
  rw [←add_assoc a] at L
  exact K x y o (fun X=>ij (congrArg Fin.val X)) (fun X=>il (congrArg Fin.val X))
    (fun X=>jl (congrArg Fin.val X)) R (line_congr (B x) (Y x) (B y) (Y y) (B o) (Y o) L)

theorem short (K:Separated p a (e+1+1) (fun i=>add p (a+(e+1)) (row z ρ i) (φ i))):
    Short p a (e+1+1) (replace z ρ φ e):=by
  have Y (i:Fin (p^a)):(add p (a+(e+1)) (row z ρ i) (φ i)).2≡
      (Rows.graph p a (replace z ρ φ e) i).2 [ZMOD (p:ℤ)^(a+(e+1+1))]:=by
    rw [heights]
  intro i I j J t T P
  let x:Fin (p^a):=⟨i,I⟩
  let y:Fin (p^a):=⟨j,J⟩
  have N:x≠y:=by
    intro L
    have B:i=j:=congrArg Fin.val L
    exact P.2 (by simp [B])
  have G:=(K x y N).change (C:=Rows.graph p a (replace z ρ φ e) y)
    (level y (ρ y)).symm (Y y)
  exact (fast N).mp (G.symm.change (C:=Rows.graph p a (replace z ρ φ e) x)
    (level x (ρ x)).symm (Y x)).symm _ T P

theorem block (H:Lip p z)
    (K:Avoids (hazards 1 1 p a (e+1) (row z ρ)) φ):Block p a (a+(e+1+1)):=by
  obtain ⟨L,Q⟩:=avoidsHazards.mp K
  exact ⟨e+1,rfl,_,free H L,short Q⟩

#print axioms block

end Column

end Repair

end Torus.Compression
