import TorusFiveArborSectorJoin
namespace Torus.Pencil.Arbor.Depth.Sector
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

def Uniform (k:ℕ) (A:F):ℕ→(ℕ→F)→Prop
  | 0,f=>groupSize 3 (k+1) f A=2*3^k
  | t+1,f=>∀i:F,Uniform k A t (f ∘ put i)

theorem Uniform.down (G:Uniform k A (t+1) f) (i:F):Uniform k A t (f ∘ put i):=
  G i

theorem Uniform.count (G:Uniform k A t f):
    groupSize 3 (k+t+1) f A=2*3^(k+t):=by
  induction t generalizing f with
  | zero=>exact G
  | succ t ih=>
    rw [←add_assoc k t 1,sizes]
    have K:=sum_congr (s₁:=univ) (s₂:=univ)
      (f:=fun i:F=>groupSize 3 (k+t+1) (f ∘ put i) A)
      (g:=fun _:F=>2*3^(k+t)) rfl (fun i _=>ih (G.down i))
    rw [K,sum_const,card_univ,ZMod.card,smul_eq_mul,pow_succ' 3 (k+t)]
    omega

theorem Uniform.find (G:Uniform k A t f):
    ∃x<3^(k+t+1),f x=A:=by
  have E:0<groupSize 3 (k+t+1) f A:=by rw [G.count];positivity
  obtain ⟨x,X⟩:=card_pos.mp E
  obtain ⟨X,V⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X,V⟩

theorem Uniform.other (G:Uniform k A t f):
    ∃x<3^(k+t+1),f x≠A:=by
  have E:0<away 3 (k+t+1) f A:=by
    have H:=away_sum 3 (k+t+1) f A
    rw [G.count,pow_succ' 3 (k+t)] at H
    have :=Nat.pow_pos (by decide:0<3) (n:=k+t)
    omega
  obtain ⟨x,X⟩:=card_pos.mp E
  obtain ⟨X,V⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X,V⟩

theorem Uniform.outside (G:Uniform k A (t+1) f) (i:F):
    Beyond 3 (k+t+1) f i A:=by
  obtain ⟨y,Y,V⟩:=(G.down (i+1)).other
  exact ⟨i+1,by simp,y,Y,V⟩

theorem Uniform.visible (G:Uniform k A (t+1) f)
    (V:Binary (k+t+2) f A B) (N:A≠B) (i:F):Visible 3 (k+t+1) f i A:=by
  apply Visible.of_common N
  intro l _
  obtain ⟨y,Y,C⟩:=(G.down l).other
  exact ⟨y,Y,((V.down l) _ Y).resolve_left C⟩
end Torus.Pencil.Arbor.Depth.Sector
