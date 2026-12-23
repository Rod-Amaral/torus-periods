import TorusFiveArborStreamPair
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

def PairedOrEmpty (a:ℕ) (z:ℕ→ℤ):Prop :=
  ∀x<3^(a+1),Paired a z x ∨ ∀r:F,r≠0→load (a+1) 1 r z x=0

theorem quiet_empty (H:Feasible 3 (a+1) n z) (Q:Quiet 3 (a+1) z)
    (R:r≠0) (W:Loose a z r):
    ∀x<3^(a+1),∀s:F,s≠0→load (a+1) 1 s z x=0:=by
  have E:=quiet_level (H.raise_height (Nat.le_succ n)) Q R W
  intro x X s N
  rw [shift_load H.lip Q 0 s X]
  exact E x X s (mem_units.mpr N)

theorem sparse (H:Feasible 3 (a+1) n z) (P₁:¬Active (root 3 z))
    (R:r≠0) (W:Loose a z r):
    PairedOrEmpty a z ∧ (¬Quiet 3 (a+1) z→PeaksAt a z):=by
  induction a generalizing z with
  | zero=>
    have Q:=all_quiet (a:=0) H.lip P₁ (fun _=>zero_quiet 3 _)
    exact ⟨fun x X=>.inr (quiet_empty H Q R W x X),fun U=>False.elim (U Q)⟩
  | succ a ih=>
    have H₁:=H.raise_height (Nat.le_succ n)
    obtain ⟨α,β,D⟩:=data_of H₁
    rcases D.cases H P₁ R W with I|S
    · have K (i:F):=ih (H₁.restrict i) (D.mute (a:=a) H.lip P₁ I i).1 (W.sub H.lip i)
      have V (i s:F) (N:s≠0) (x:ℕ):
          load (a+2) 1 s z (put i x)=3*load (a+1) 1 s (child z i) x:=by
        rw [load_step H.lip,(D.mute H.lip P₁ I i).2 s N,zero_add]
      constructor
      · intro x X
        let i:F:=x
        have Y:x/3<3^(a+1):=(Nat.div_lt_iff_lt_mul (by decide:0<3)).mpr (by rwa [←pow_succ])
        rcases (K i).1 _ Y with T|T
        · left
          intro s N
          have L:=T s N
          rw [←put_self 3 x,V _ s N,pow_succ']
          dsimp [i] at L
          omega
        right
        intro s N
        rw [←put_self 3 x,V _ s N,T s N,mul_zero]
      intro Q s N
      obtain ⟨i,U⟩:=not_forall.mp (fun E=>Q (all_quiet H.lip P₁ E))
      obtain ⟨x,X,L⟩:=(K i).2 U s N
      refine ⟨_,put_lt i X,?_⟩
      rw [V _ s N,pow_succ']
      omega
    exact ⟨fun _ X=>.inl (D.paired H P₁ S X),fun _=>D.peak H P₁ S⟩

end Torus.Pencil.Arbor.Depth.Stream
