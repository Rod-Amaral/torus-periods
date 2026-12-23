import TorusFiveArborSheafMap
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

omit [Fact p.Prime] in
theorem alter (L:Meets p d q z x y h) (A:(p:ℤ)^j∣(y:ℤ)-x)
    (Q:(p:ℤ)^k∣(s:ℤ)-q) (B:h=j+k):Meets p d s z x y h:=by
  subst h
  exact change_slope A L Q

theorem view (H:Free p b n z) (P:Facing p b d r z V U) (R:r≠0)
    (K:0<h) (L:h≤b) (W:w∈U) (M:Meets p d q z x w h) (D:(q:F)=r):
    (V.filter (fun y=>Meets p d q z x y h)).card=p^(b-h):=by
  obtain ⟨φ,J,I,B⟩:=reorder H P (by omega) R W
  let Z:=V.filter (fun y=>Meets p d q z x y h)
  have E:Z.image φ=(range (p^b)).filter (fun t:ℕ=>(p:ℤ)^h∣(t:ℤ)-q):=by
    ext t
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨y,Y,rfl⟩
      obtain ⟨Y,T⟩:=mem_filter.mp Y
      have A:φ y∈rays b r:=J ▸ mem_image_of_mem φ Y
      exact ⟨(mem_filter.mp A).1,precise (P.hits y Y _ W).1
        (T.flip.trans M) (trim (B _ Y) L)⟩
    rintro ⟨T,F₁⟩
    have C:(p:ℤ)^1∣(t:ℤ)-q:=dvd_trans (pow_dvd_pow _ K) F₁
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at C
    have A:t∈rays b r:=mem_filter.mpr ⟨T,by simpa [D,eq_comm] using C⟩
    rw [←J] at A
    obtain ⟨y,Y,rfl⟩:=mem_image.mp A
    have M₁:Meets p d (φ y) z y w h:=trim (B _ Y) L
    have M₂:Meets p d q z y w h:=
      alter M₁ (P.hits _ Y _ W).1.1 (by rwa [←neg_sub (φ y:ℤ),dvd_neg]) (by omega : h=0+h)
    exact ⟨y,mem_filter.mpr ⟨Y,M.trans M₂.flip⟩,rfl⟩
  rw [←card_image_iff.mpr (I.mono (show (↑Z:Set ℕ)⊆↑V from filter_subset _ _)),E,
    Tree.residue_size L]

end Torus.Pencil.Arbor.Depth.Sheaf
