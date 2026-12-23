import TorusFiveArborClusterHeight
namespace Torus.Pencil.Arbor.Depth.Narrow
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
local notation "V5"=>ZMod 5
variable {G:ℕ→ZMod 5→ZMod 5}
variable {q₁ q₂ : ℕ→Prop}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

def band (p:ℕ) [Fact p.Prime] : Finset (ℕ×ZMod p):=
  insert (2,1) (({0,1}:Finset ℕ) ×ˢ units p)

theorem inside (p m:ℕ) [Fact p.Prime] : band p⊆Allowed p (m+3+1):=by
  rintro ⟨d,r⟩ W
  simp only [band,mem_insert,Prod.mk.injEq,mem_product,mem_singleton,mem_units] at W
  apply allowed_iff.mpr
  rcases W with ⟨rfl,rfl⟩|⟨D,N⟩
  · exact ⟨by omega,.inl one_ne_zero⟩
  exact ⟨by omega,.inl N⟩

theorem size (p:ℕ) [Fact p.Prime] : (band p).card=2*(p-1)+1:=by
  rw [band,card_insert_of_notMem (by simp),card_product,units_card]
  simp

def Need (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),(p-1)*p^a≤useU p (a+1) z x+
    (∑r∈units p,load (a+1) 1 r z x)+load (a+1) 2 (1:ZMod p) z x

theorem need (H:Feasible p (m+3) (2*(m+3)+1) z):Need p (m+2) z:=by
  intro x X
  let f (w:ℕ×F):= load (m+3) w.1 w.2 z x
  have B:=inside p m
  have W:(m+3)*(p-1)*p^(m+2)≤∑w∈Allowed p (m+3+1),f w:=atom_total H.lip (m+2) (m+3) x
  have C:∀w∈Allowed p (m+3+1) \ band p,f w≤p^(m+2):=by
    rintro ⟨d,r⟩ D
    obtain ⟨J,T⟩:=allowed_iff.mp (mem_sdiff.mp D).1
    rcases T with R|R
    · exact load_any H.free X R
    exact top_limit H.free (by omega) X _
  have E:=sum_le_card_nsmul _ _ _ C
  rw [smul_eq_mul] at E
  have U:=card_sdiff_add_card_eq_card B
  rw [size,allowed_size (by omega)] at U
  have Y:((Allowed p (m+3+1) \ band p).card+(p-1))*p^(m+2)=(m+3)*(p-1)*p^(m+2):=by
    apply congrArg (·*p^(m+2))
    rw [Nat.add_mul,one_mul] at U
    omega
  rw [add_mul] at Y
  have Z: (∑w∈band p,f w)=load (m+3) 2 (1:F) z x+
      (useU p (m+3) z x+∑r∈units p,load (m+3) 1 r z x):=by
    rw [band,sum_insert (by simp),sum_product,sum_pair (by decide:(0:ℕ)≠1)]
    rfl
  rw [←sum_sdiff B,Z,←Y] at W
  change (p-1)*p^(m+2)≤useU p (m+3) z x+(∑r∈units p,load (m+3) 1 r z x)+load (m+3) 2 (1:F) z x
  rw [add_comm _ (load (m+3) 2 (1:F) z x)]
  exact Nat.le_of_add_le_add_left (W.trans (Nat.add_le_add_right E _))

end Torus.Pencil.Arbor.Depth.Narrow
