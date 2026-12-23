import TorusFiveArborStreamSparse
namespace Torus.Pencil.Arbor.Depth.Stream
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
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}

def Modest (a b:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<3^(a+1),3*waste 3 (a+1) b z x<11*3^a

theorem Modest.down (E:Modest (a+1) b z) (L:Lip 3 z) (i:F):
    Modest a b (child z i):=by
  intro x X
  have K:=E _ (put_lt i X)
  rw [pow_succ'] at K
  have B:=waste_branch L i (a+1) b x
  omega

theorem Modest.live (E:Modest (a+2) b z) (H:Feasible 3 (a+3) (a+3+(b+1)) z)
    (Q:¬Quiet 3 (a+3) z) (D₁:¬Active (root 3 z)) (I:F):
    ¬Quiet 3 (a+2) (child z I):=by
  intro T
  have U:Feasible 3 (a+2) (a+2+(b+1)) (child z I):=by
    rw [show a+3+(b+1)=a+2+(b+1)+1 by omega] at H
    exact H.restrict I
  obtain ⟨x,X,W⟩:=Trio.ternary_short U
  let J (s:ZMod 3):=((0:ℕ),s)
  let S:Finset (ℕ×ZMod 3):=(units 3).image J
  have S₁:S⊆Allowed 3 (b+1):=by
    intro w M
    obtain ⟨r,R,rfl⟩:=mem_image.mp M
    exact allowed_iff.mpr ⟨Nat.succ_pos _,.inl (mem_units.mp R)⟩
  have A₁:=waste_add (i:=I) (x:=x) (a:=a+2) H.lip S₁ (by
    intro w M
    obtain ⟨r,R,rfl⟩:=mem_image.mp M
    exact gap_zero T (mem_units.mp R) _)
  have D₂:(3-1)*3^(a+2)≤∑w∈S,gap (a+2+1) w.1 w.2 z (put I x):=by
    have I₁:Function.Injective J:=fun _ _ W=>congrArg Prod.snd W
    unfold S
    rw [sum_image I₁.injOn]
    have M:(3-1)*3^(a+2)=∑_∈units 3,3^(a+2):=by rw [sum_const,units_card,smul_eq_mul]
    rw [M]
    exact sum_le_sum (fun r R=>(H.exit_holes Q D₁ T r R x X).gap)
  change 5*3^(a+1)≤3*waste 3 (a+2) b (child z I) x at W
  have A₂:=E _ (put_lt I X)
  rw [pow_succ' _ (a+1)] at D₂ A₂
  omega

theorem Modest.paired (E:Modest a b z) (H:Feasible 3 (a+1) (a+1+(b+1)) z)
    (Q:¬Quiet 3 (a+1) z) (P₁:¬Active (root 3 z))
    (R:r≠0) (W:Loose a z r):∀x<3^(a+1),Paired a z x:=by
  induction a generalizing z with
  | zero=>exact (Q (all_quiet H.lip P₁ (fun _=>zero_quiet 3 _))).elim
  | succ a ih=>
    rw [show a+1+1+(b+1)=a+1+(b+1)+1 by omega] at H
    obtain ⟨α,β,D⟩:=data_of H
    rcases D.cases H P₁ R W with I|S
    · have J (l:F):¬Active (root 3 (child z l)):=(D.mute (a:=a) H.lip P₁ I l).1
      have A (i:F):¬Quiet 3 (a+1) (child z i):=by
        cases a with
        | zero=>exact (Q (all_quiet H.lip P₁
            (fun l=>all_quiet (Lip.sub H.lip l) (J l) (fun _=>zero_quiet 3 _)))).elim
        | succ a=>
          rw [show a+1+1+(b+1)+1=a+3+(b+1) by omega] at H
          exact E.live H Q P₁ i
      intro x X s N
      have Y:x/3<3^(a+1):=(Nat.div_lt_iff_lt_mul (by decide:0<3)).mpr (by rwa [←pow_succ])
      let i:F:=x
      have B:=ih (E.down H.lip i) (H.restrict i) (A i) (J i) (W.sub H.lip i) _ Y s N
      dsimp [i] at B
      rw [←put_self 3 x,load_step H.lip,(D.mute H.lip P₁ I _).2 s N,zero_add,pow_succ']
      omega
    exact fun _ X=>D.paired H P₁ S X

end Torus.Pencil.Arbor.Depth.Stream
