import TorusFiveArborCleftContact
namespace Torus.Pencil.Arbor.Depth.Sheaf
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c : ℕ} {X Z:ℤ}

def rays (m:ℕ) (r:F):Finset ℕ:=(range (p^m)).filter (fun w:ℕ=>(w:F)=r)

theorem number (K:0<h) (r:F):(rays h r).card=p^(h-1):=by
  have E:rays h r=(range (p^h)).filter
      (fun j:ℕ=>(p:ℤ)^1∣(j:ℤ)-r.val):=by
    apply filter_congr
    intro j _
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp [eq_comm]
  rw [E,Tree.residue_size K]

theorem reorder (H:Free p b n z) (P:Facing p b d r z V U) (J:0<b) (R:r≠0) (W:w∈U):
    ∃φ:ℕ→ℕ,V.image φ=rays b r ∧ Set.InjOn φ V ∧
      ∀x∈V,Meets p d (φ x) z x w b:=by
  have A (x:ℕ) (X:x∈V):∃t<p^b,(t:F)=r ∧ Meets p d t z x w b:=
    Sector.extend (P.hits _ X _ W).1 (P.hits _ X _ W).2 J
  choose! φ B using A
  have I:Set.InjOn φ V:=by
    intro x X y Y E
    have Q:=(B y Y).2.2
    rw [←E] at Q
    have Z (v:ℕ) (M:v∈V):w≠v:=by
      rintro rfl
      exact (P.hits _ M _ W).1.2 (by simp)
    exact unique_hit H (P.outside _ W) ((B _ X).2.1.trans_ne R) (P.inside _ X) (P.inside _ Y)
      ⟨Z x X,(B x X).2.2.flip⟩ ⟨Z y Y,Q.flip⟩
  refine ⟨φ,?_,I,fun _ X=>(B _ X).2.2⟩
  apply eq_of_subset_of_card_le
  · intro q Q
    obtain ⟨x,X,rfl⟩:=mem_image.mp Q
    exact mem_filter.mpr ⟨mem_range.mpr (B x X).1,(B _ X).2.1⟩
  rw [card_image_iff.mpr I,P.full,number J]

end Torus.Pencil.Arbor.Depth.Sheaf
