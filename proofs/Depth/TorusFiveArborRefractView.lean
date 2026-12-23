import TorusFiveArborRefractLift
namespace Torus.Pencil.Arbor.Depth.Refract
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
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Quorum
variable {L:F→Quorum.Poll} {D:Quorum.Poll} {c g₁ g₂:ℕ} {U V:Finset ℕ} {o₁ o₂:ℕ}
open Torus.Pencil.Arbor.Depth.Chord Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Rift
variable {a₀:ℕ}

structure View (a d:ℕ) (z:ℕ→ℤ):Prop where
  lip:Lip 3 z
  slots:∀{x q:ℕ} {U:Finset ℕ},x<3^(a+2)→(q:F)≠0→
    (∀y∈U,y<3^(a+2) ∧ Exact 3 0 ((y:ℤ)-x) ∧ Chord.Near (a+1) d q z x y)→U.card≤3

theorem view (J:a+2≤b) (D₁:d+1≤a+2)
    (H:Feasible 3 b n z) (T:Tint 3 b d z f)
    (G:∀u:F,Gain b (d+1) z f u):View a d z:=
  ⟨H.lip,fun X R K=>compressed J D₁ H T G X R K⟩

theorem image_set (H:View a d z) (T:Tint 3 (a+2) d z f)
    (G:Gain (a+2) (d+1) z f v) (I:i≠l) (R:r≠0) (E:v-u=r*(l-i))
    (X:Mark a (f ∘ put i) u s x) (B:Quorum.Pack a (f ∘ put l) v j N):
    ∃V:Finset ℕ,V⊆rays a r ∧ V.card=N ∧ ∀q∈V,
      ∃y,Mark a (f ∘ put l) v j y ∧ Chord.Near (a+1) d q z (put i x) (put l y):=by
  obtain ⟨U,rfl,Y,J⟩:=B
  have L (y:ℕ) (M:y∈U):∃q:ℕ,q<3^(a+1) ∧ (q:F)=r ∧
      Chord.Near (a+1) d q z (put i x) (put l y):=by
    obtain ⟨W,K⟩:=Sector.aim T (Y y M).1 X.1 (Y y M).2.1 X.2.1 E I
    exact Sector.extend W K (by omega)
  choose! g P using L
  refine ⟨U.image g,?_,?_,?_⟩
  · intro q Q
    obtain ⟨y,M,rfl⟩:=mem_image.mp Q
    exact mem_filter.mpr ⟨mem_range.mpr (P y M).1,(P y M).2.1⟩
  · apply card_image_iff.mpr
    intro y M t O D
    have B₁:=P t O
    rw [←D] at B₁
    have B₂:=B₁.2.2.flip.follow (P y M).2.2
    exact J t O y M (one_less (B₂.tied H.lip G (put_lt l (Y t O).1) (put_lt l (Y y M).1)
      (Y t O).2.1 (Y y M).2.1 (by rw [(P y M).2.1];exact R) (by omega)))
  intro q Q
  obtain ⟨y,M,rfl⟩:=mem_image.mp Q
  exact ⟨y,Y y M,(P y M).2.2⟩


theorem double_block (H:View a d z) (G:∀u:F,Gain (a+2) (d+1) z f u)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:(q:F)≠0)
    (X:Mark a (f ∘ put i) u 1 x) (Y:Mark a (f ∘ put l) v 1 y) (T:t<3^(a+1))
    (V:Chord.Near (a+1) d q z (put h t) (put i x))
    (W:Chord.Near (a+1) d q z (put h t) (put l y)):False:=by
  obtain ⟨b,B,Z,P⟩:=marked H.lip (G u) X q
  obtain ⟨c,C,M,S⟩:=marked H.lip (G v) Y q
  let L₁:Finset ℕ:={put i x,put i b,put l y,put l c}
  have U:=H.slots (U:=L₁) (put_lt h T) R
  have E:L₁.card≤3:=by
    apply U
    intro w W₁
    simp only [L₁,mem_insert,mem_singleton] at W₁
    rcases W₁ with rfl|rfl|rfl|rfl
    · exact ⟨put_lt i X.1,exact_edge J _ _,V⟩
    · exact ⟨put_lt i B,exact_edge J _ _,V.follow P⟩
    · exact ⟨put_lt l Y.1,exact_edge K _ _,W⟩
    exact ⟨put_lt l C,exact_edge K _ _,W.follow S⟩
  have A:put i x≠put i b:=fun D=>Z (put_injective i D.symm)
  have D:put l y≠put l c:=fun D=>M (put_injective l D.symm)
  simp [L₁,A,D,diff_put I] at E


theorem triple_block (H:View a d z) (G:Gain (a+2) (d+1) z f u)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:(q:F)≠0)
    (X:Mark a (f ∘ put i) u 0 x) (B:Mark a (f ∘ put i) u 0 b)
    (C:Mark a (f ∘ put i) u 0 c) (A:x≠b) (D:x≠c) (E:b≠c)
    (P:(3:ℤ)^a∣(b:ℤ)-x) (S:(3:ℤ)^a∣(c:ℤ)-x)
    (Y:y<3^(a+1)) (T:t<3^(a+1))
    (V:Chord.Near (a+1) d q z (put h t) (put i x))
    (W:Chord.Near (a+1) d q z (put h t) (put l y)):False:=by
  let L₁:Finset ℕ:={put i x,put i b,put i c,put l y}
  have U:=H.slots (U:=L₁) (put_lt h T) R
  have M:L₁.card≤3:=by
    apply U
    intro w W₁
    simp only [L₁,mem_insert,mem_singleton] at W₁
    rcases W₁ with rfl|rfl|rfl|rfl
    · exact ⟨put_lt i X.1,exact_edge J _ _,V⟩
    · exact ⟨put_lt i B.1,exact_edge J _ _,V.follow (three H.lip G X B P q)⟩
    · exact ⟨put_lt i C.1,exact_edge J _ _,V.follow (three H.lip G X C S q)⟩
    exact ⟨put_lt l Y,exact_edge K _ _,W⟩
  simp [L₁,(put_injective i).ne A,(put_injective i).ne D,(put_injective i).ne E,diff_put I] at M


end Torus.Pencil.Arbor.Depth.Refract
