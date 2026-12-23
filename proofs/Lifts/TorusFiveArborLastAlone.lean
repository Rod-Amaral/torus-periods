import TorusFiveArborTallCases
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

def Full (p m d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (r:ZMod p) (x y:ℕ):Prop :=
  Exact p m ((y:ℤ)-x) ∧ matchAt p d m r ((y:ℤ)-x) (z y-z x)

theorem Full.alone (H:Feasible p (m+1) n z) (X:x<p^(m+1)) (Y:y<p^(m+1)) (U:u<p^(m+1))
    (I:u≠y) (R:r≠0 ∨ n≤m+1+(d+1)) (F:Full p m d z r x y):
    ¬meets (m+1) d z r x u:=by
  rintro ⟨j,J,E,B⟩
  have K:load (m+1) d r z x≤p^m:=by
    rcases R with A|A
    · exact load_any H.free X A
    exact top_limit H.free A X _
  let f:=fun v:ℕ=>wt (m+1) d r ((v:ℤ)-x) (z v-z x)
  have L:({u,y}:Finset ℕ)⊆range (p^(m+1)):=by
    intro w W
    rcases mem_insert.mp W with rfl|V
    · exact mem_range.mpr U
    rw [mem_singleton.mp V]
    exact mem_range.mpr Y
  have V:=sum_le_sum_of_subset (f:=f) L
  rw [sum_pair I] at V
  have Q:=V.trans K
  dsimp only [f] at Q
  rw [wt_exact _ _ J E,ite_eq_left B,wt_exact _ _ (Nat.lt_succ_self m) F.1,
    ite_eq_left F.2] at Q
  exact (Nat.not_lt_of_ge Q) (Nat.lt_add_of_pos_left (Nat.pow_pos (prime p).pos))

def Same (p m x y:ℕ):Prop:=(p:ℤ)^m∣(y:ℤ)-x

def Rows (p m:ℕ) (S:Finset ℕ):Prop:=∀x∈S,∀y∈S,Same p m x y → x=y

theorem avoid (H:Feasible p (m+1) n z) (L:S⊆range (p^(m+1))) (G:Rows p m S)
    (R:r≠0 ∨ n≤m+1+(d+1)) (A:∀x∈S,∃y<p^(m+1),Full p m d z r x y):
    Avoid (m+1) d z r S:=by
  intro x X u U
  obtain ⟨y,Y,F⟩:=A _ X
  have V:u≠y:=by
    rintro rfl
    have Q:=G x X u U F.1.1
    exact F.1.2 (by simp [Q])
  exact F.alone H (mem_range.mp (L X)) Y (mem_range.mp (L U)) V R

end Last

end Torus.Chain.Canopy
