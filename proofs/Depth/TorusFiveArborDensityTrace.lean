import TorusFiveArborDensityEnvelope
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

def projected (f:ℕ→F) (ρ:F) :ℕ→F:=fun x=>f x-ρ*x

theorem on_row (f:ℕ→F) (ρ B:F) (a:ℕ) (i:F):
    groupSize p a (projected f ρ ∘ put i) B=
    groupSize p a (f ∘ put i) (B+ρ*i):=by
  simp only [groupSize,projected,Function.comp_apply,put_cast,sub_eq_iff_eq_add]

theorem off_row (f:ℕ→F) (ρ B:F) (a:ℕ) (i:F):
    (∑j∈univ.erase i,groupSize p a (projected f ρ ∘ put j) B)=
      outside a f i (B+ρ*i) ρ:=by
  unfold outside
  apply sum_congr rfl
  intro l _
  rw [on_row,show B+ρ*i+ρ*(l-i)=B+ρ*l by ring]

theorem projection (O:2<p) (J:0<a) (H:Feasible p (a+1+b+1) (n+1) z)
    (T:Tint p (a+1+b+1) (d+1) z f)
    (K:n≤heightIndex p (a+1)+(d+1)+b)
    (Q:∀i A:F,Settled p (a+1+b) (b+1) (f ∘ put i) A) (R:ρ≠0) (B:F):
    (p+1)*groupSize p (a+1+b+1) (projected f ρ) B ≤ 2*p*p^(a+1+b):=by
  rw [count]
  apply envelope O _ (fun i=>basic _ _ _)
  · intro i V
    rw [on_row] at V
    obtain ⟨x,X⟩:=card_pos.mp V
    obtain ⟨X,C⟩:=mem_filter.mp X
    have D:=load_any (d:=d+1) H.free (put_lt i (mem_range.mp X)) R
    rw [load_step H.lip] at D
    rw [←add_sum_erase _ _ (mem_univ i),off_row]
    exact Nat.add_le_add_left ((below T (mem_range.mp X) (i:=i) C ρ).trans
      ((Nat.le_add_right _ _).trans D)) _
  intro i V
  rw [on_row] at V
  rw [on_row,off_row]
  exact line J H T K (Q _ _) R V

end Torus.Pencil.Arbor.Depth.Density
