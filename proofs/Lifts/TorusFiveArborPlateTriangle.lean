import TorusFiveArborPlatePair
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

theorem distinct_dir (C:Clear 3 2 F G E) (I:i∈E) (J:j∈E) (L:l∈E)
    (D:LocalPair F G i j) (N:LocalPair F G i l) (M:j≠l):
    direction F G i j≠direction F G i l:=by
  intro V
  let T:ℤ:=(direction F G i j).val
  have K:(T:ZMod 3)=direction F G i j:=by simp [T]
  exact C _ I _ J _ L D.ne N.ne M T _ (self_on _ _ _ _) (D.relate K) (N.relate (K.trans V))

theorem all_three {a b c:ZMod 3} (N:a≠b) (M:b≠c) (L:c≠a)
    (r:ZMod 3):r=a ∨ r=b ∨ r=c:=by
  have E:∀a b c r:ZMod 3,¬(a≠b ∧ b≠c ∧ c≠a ∧ r≠a ∧ r≠b ∧ r≠c):=by decide
  by_contra! R
  exact E a b c r ⟨N,M,L,R.1,R.2.1,R.2.2⟩

theorem triangle (C:Clear 3 2 F G E) (I:i∈E) (J:j∈E) (L:l∈E)
    (D:LocalPair F G i j) (N:LocalPair F G i l) (M:LocalPair F G j l)
    (U:u∈E) (R:residue F i≠residue F u):False:=by
  have A:=distinct_dir C I J L D N M.ne
  have B:=distinct_dir C L I J N.rev M.rev D.ne
  rw [rev_dir F G i,rev_dir F G j] at B
  have Q:=distinct_dir C J L I M D.rev N.ne.symm
  rw [rev_dir F G i j] at Q
  let r:ZMod 3:=(residue G u-residue G i)/(residue F u-residue F i)
  have W:residue G u=residue G i+r*(residue F u-residue F i):=by
    unfold r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr R.symm)];ring
  rcases all_three A B Q r with P|P|P
  · exact D.ban C I J U R P.symm W
  · exact N.ban C I L U R P.symm W
  exact M.ban C J L U (D.col ▸ R) P.symm (by rw [←D.tag,←D.col];exact W)

def fanline (E:Finset ι) (F G:ι→ℤ) (a t c:ZMod 3):=
  group (group E F a) G (c+t*a)

theorem fanline_fixed (E:Finset ι) (F G:ι→ℤ) (a t c:ZMod 3):
    Fixed F (fanline E F G a t c) a:=fun _ X=>(mem_group.mp (mem_group.mp X).1).2

theorem fanline_sub (E:Finset ι) (F G:ι→ℤ) (a t c:ZMod 3):
    fanline E F G a t c⊆E.filter (fun x=>On 3 1 F G x t.val c.val):=by
  intro x X
  obtain ⟨V,Y⟩:=mem_group.mp X
  obtain ⟨W,L⟩:=mem_group.mp V
  refine mem_filter.mpr ⟨W,?_⟩
  rw [On,pow_one,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  change residue G x=t*residue F x+c
  rw [Y,L,add_comm]

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
