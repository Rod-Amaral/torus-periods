import TorusFiveArborLensThrough
namespace Torus.Pencil.Arbor.Depth.Lens
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

def Woven (k:ℕ) (A B:F) : ℕ→(ℕ→F)→Prop
  | 0,f=>3^k≤groupSize 3 (k+1) f A ∧ 3^k≤groupSize 3 (k+1) f B
  | t+1,f=>(∀i:F,Woven k A B t (f ∘ put i)) ∧
     (t=0→3^(k+t+1)<groupSize 3 (k+t+2) f A ∧ 3^(k+t+1)<groupSize 3 (k+t+2) f B)

theorem Woven.down (G:Woven k A B (t+1) f) (i:F):Woven k A B t (f ∘ put i):=
  G.1 i

theorem Woven.flip (G:Woven k A B t f):Woven k B A t f:=by
  induction t generalizing f with
  | zero=>exact ⟨G.2,G.1⟩
  | succ t ih=>exact ⟨fun i=>ih (G.down i),fun H=>(G.2 H).symm⟩

theorem Woven.large (G:Woven k A B t f) (P:0<t):
    3^(k+t)<groupSize 3 (k+t+1) f A:=by
  induction t generalizing f with
  | zero=>omega
  | succ t ih=>
    by_cases J:t=0
    · exact (G.2 J).1
    have H:=sum_lt_sum_of_nonempty (s:=univ) (f:=fun _:F=>3^(k+t))
      (g:=fun i:F=>groupSize 3 (k+t+1) (f ∘ put i) A) univ_nonempty
      (fun i _=>ih (G.down i) (by omega))
    rw [←sizes,sum_const,card_univ,ZMod.card,smul_eq_mul,←pow_succ'] at H
    exact H

theorem Woven.find (G:Woven k A B t f):
    ∃x<3^(k+t+1),f x=A:=by
  have P:0<groupSize 3 (k+t+1) f A:=by
    by_cases J:0<t
    · exact (Nat.pow_pos (by decide)).trans (G.large J)
    have E:t=0:=by omega
    subst t;exact (Nat.pow_pos (by decide)).trans_le G.1
  obtain ⟨x,X⟩:=card_pos.mp P
  obtain ⟨X,V⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X,V⟩

theorem Woven.reach (G:Woven k A B t f) (v:ℤ):
    ∃x<3^(k+t+1),f x=A ∧ (3:ℤ)^t∣(x:ℤ)-v:=by
  induction t generalizing f v with
  | zero=>
    obtain ⟨x,X,C⟩:=G.find
    exact ⟨x,X,C,by simp⟩
  | succ t ih=>
    let i:F:=v
    have P:(↑(3:ℕ):ℤ)∣v-i.val:=by
      rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simp [i]
    obtain ⟨b,K⟩:=P
    obtain ⟨x,X,C,V⟩:=ih (G.down i) b
    refine ⟨put i x,put_lt i X,C,?_⟩
    rw [pow_succ',show (put i x:ℤ)-v=3*((x:ℤ)-b) by
      simp only [put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];simp only [Nat.cast_ofNat] at K;omega]
    exact mul_dvd_mul_left _ V
end Torus.Pencil.Arbor.Depth.Lens
