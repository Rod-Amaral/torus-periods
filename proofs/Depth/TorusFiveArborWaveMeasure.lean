import TorusFiveArborWavePoint
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}

theorem column (T:Tint 3 3 2 z f) (J:f 0=0) (C:Policy 3) (i u:F):
    groupSize 3 2 (f ∘ put i) u=points (panel z C 1 i u):=by
  rw [Duet.sizes,Globe.panel,Window.layout,Window.nextSize,tag_count]
  apply sum_congr rfl
  intro l _
  have K:Wing.part (pad z) 0 i (centre z) 3 l u=
      univ.filter (fun v:F=>f (put i (put l v.val))=u):=by
    ext v
    rw [member (d:=1) T J,mem_filter,and_iff_right (mem_univ _)]
  rw [arr,K,groupSize,card_filter,card_filter,sum_digits 3 0]
  simp only [pow_zero,sum_range_one,put_zero,Function.comp_apply]

theorem measure (T:Tint 3 3 2 z f) (J:f 0=0) (C:Policy 3) (u:F):
    groupSize 3 3 f u=quantity (panel z C 1) u:=by
  rw [Duet.sizes,Wing.sum3 _ 0,zero_add,show (0:F)-1=2 by decide]
  simp only [column T J C,quantity]

theorem count_cell (M:Map') (i u:F):
    quantity M u=points (M i u)+beam (loadMap M) i u 0:=by
  have K (l:F):(∑j:F,points (M j u))=points (M l u)+beam (loadMap M) l u 0:=by
    rw [Wing.sum3 _ l,beam,add_zero,sub_zero,add_assoc]
    rfl
  rw [←K,Wing.sum3 _ 0,zero_add,show (0:F)-1=2 by decide]
  rfl

theorem Micro.heavy (G:Micro b z C) (T:Tint 3 3 2 z f) (J:f 0=0)
    (P:14≤groupSize 3 3 f u):
    groupSize 3 3 f u=14 ∧ ∃x<27,f x=u ∧ 70≤∑w∈Allowed 3 (b+1),C x w.1 w.2:=by
  obtain ⟨i,I⟩:∃i:F,5≤points (panel z C 1 i u):=by
    by_contra! R
    rw [measure T J C,quantity] at P
    have :=R 0
    have :=R 1
    have :=R 2
    omega
  have E:points (panel z C 1 i u)=5:=by have:=G.shape.1 i u;omega
  have Q:=due G T J I (fun x X _=>G.bound x X)
  have W:=measure T J C u
  rw [count_cell _ i,E] at W
  refine ⟨by omega,?_⟩
  by_contra! R
  have K:=due G T J I (n:=69) (fun x X B=>Nat.le_of_lt_succ (R x X B))
  omega

end Torus.Pencil.Arbor.Depth.Wave
