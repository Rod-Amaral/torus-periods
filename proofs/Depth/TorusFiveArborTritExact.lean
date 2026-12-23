import TorusFiveArborTritMerge
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3

theorem projected [Fact p.Prime] {f:Fin N→Point} (h:Grid 3 p (b+1) 4 f)
    (wide:Wide 3 p 4) (large:7≤p) :
    ∃w:Fin N→Fin (p+1), Board b univ f w :=by
  obtain ⟨S,A,B⟩:=h.anchor large (by decide) wide
  have E (i:Fin N):projection p f i∈S:=
    B (base 3 f i) (mem_image.mpr ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩,rfl⟩)
  let g (i:Fin N):↥S:=⟨projection p f i,E i⟩
  obtain ⟨e⟩:Nonempty (↥S ↪ Fin (p+1)):=by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin]
    exact A.hi
  refine ⟨fun i=>e (g i),⟨?_,?_⟩⟩
  · intro i _ j _ G C
    have H:Set.InjOn (projection p f) (stripe f (col f j):Set (Fin N)):=
      card_image_iff.mp (h.rows (col f j)).2.1
    exact H (mem_part.mpr ⟨mem_univ _,C⟩) (mem_part.mpr ⟨mem_univ _,rfl⟩)
      (congrArg Subtype.val (e.injective G))
  intro i _ j _ l _ ij il jl G L
  apply h.cap i j l ij il jl
  refine (Torus.split h.co _ _ _).mpr ⟨L,(plane_det (Tree.prime p) _ _ _).mpr ?_⟩
  change det (g i).val (g j).val (g l).val=0
  rw [e.injective G]
  simp [det]

theorem exact_five (hp:p.Prime) (big:1430≤p) (edge:p=3^b+2):
    tau (3*p) (3^(b+1)*p)+5=3*(p+1):=by
  have B:=Duplex.Partial.at_three (u:=p+1-5) (v:=5) (w:=2) (b:=b) hp (by omega)
    (by omega) (by omega) (by decide)
  by_contra D
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨f,K⟩:=tau_spec (show 0<3*p by omega) (Nat.mul_pos (Nat.pow_pos Nat.prime_three.pos (n:=b+1)) hp.pos)
  have H:Grid 3 p (b+1) 4 f:=⟨by omega,K,by rw [Fintype.card_fin];omega,by omega⟩
  obtain ⟨w,W⟩:=projected H (by unfold Wide loss;omega) (by omega)
  have T:=W.short (by omega)
  rw [card_univ,Fintype.card_fin] at T
  omega
end Torus.Near.Trit
