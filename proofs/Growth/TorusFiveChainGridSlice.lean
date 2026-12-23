import TorusFiveChainGridBoard
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section
variable (B:Board) {i j k:I23} {c r:ℤ}

theorem Board.cut (s:Finset I23) (h:∀i∈s, ∀j∈s, B.y i%2=B.y j%2) :
    Cap 16 32 (fun i:Fin s.card=>shrink (B.pt (s.equivFin.symm i).val)):=by
  apply halve64 (fun i:Fin s.card=>B.pt (s.equivFin.symm i).val)
  · have inj:Function.Injective (fun i:Fin s.card=>(s.equivFin.symm i).val):=
      fun _ _ e=>s.equivFin.symm.injective (Subtype.ext e)
    exact fun _ _ _ a b d=>B.ok _ _ _ (inj.ne a) (inj.ne b) (inj.ne d)
  intro i j
  rw [ZMod.intCast_eq_intCast_iff]
  exact h _ (s.equivFin.symm i).property _ (s.equivFin.symm j).property

theorem Board.max_band (c:ℤ) : (B.band c).card≤18:=by
  have E:=B.cut (B.band c) (fun i hi j hj=>((B.band_mem c i).mp hi).trans ((B.band_mem c j).mp hj).symm)
  exact (le_tau (by decide) ⟨_,E⟩).trans upper32

theorem Board.max_patch (s:Finset I23) (h:∀i∈s, ∀j∈s,B.y i%4=B.y j%4) :
    s.card≤14:=by
  have E:=B.cut s (by intro i hi j hj; have:=h i hi j hj;omega)
  have D:=compress _ E (by
    intro i j
    rw [ZMod.intCast_eq_intCast_iff]
    change B.y (s.equivFin.symm i).val/2%2=B.y (s.equivFin.symm j).val/2%2
    have := h _ (s.equivFin.symm i).property _ (s.equivFin.symm j).property
    omega)
  exact (le_tau (by decide) ⟨_,D⟩).trans upper16

theorem Board.zone_limit (hc:c=0∨c=1) : (B.zone c r).card≤8:=by
  have m:=B.max_band c
  have E:=B.sum
  have h:0<(B.band (1-c)).card:=by
    rcases hc with rfl|rfl
    · rw [sub_zero];omega
    rw [sub_self];omega
  obtain ⟨a,ha⟩:=card_pos.mp h
  rw [B.band_mem] at ha
  obtain ⟨A,hA⟩:=rays64_of_cap B.pt B.ok
  let d:U:=(↑(r-B.x a),1)
  have S:=A.budget a (lane d)
  rw [hA] at S
  refine le_trans ?_ (S.trans (lanes d))
  have prop : ∀j∈B.zone c r, (B.vec j-B.vec a).1.val%2=d.1.val ∧
      (B.vec j-B.vec a).2.val%2=1:=by
    intro j hj
    rw [B.zone_mem] at hj
    change ((B.x j:H)-↑(B.x a)).val%2=(↑(r-B.x a):F).val ∧ ((B.y j:H)-↑(B.y a)).val%2=1
    rw [←Int.cast_sub,←Int.cast_sub]
    have x:=ZMod.val_intCast (n:=16) (B.x j-B.x a)
    have y:=ZMod.val_intCast (n:=16) (B.y j-B.y a)
    have z:=ZMod.val_intCast (n:=2) (r-B.x a)
    omega
  have t:∀z:V,∀b:F,z.1.val%2=b.val→z.2.val%2=1→
    1≤(rays z ∩ lane (b,1)).card:=by decide +kernel
  calc
    _ = ∑ _j ∈ B.zone c r, (1:ℕ):=by simp
    _ ≤ ∑ j ∈ B.zone c r, (rays (B.vec j-B.vec a) ∩ lane d).card:=
      sum_le_sum (fun j hj=> t _ d.1 (prop j hj).1 (prop j hj).2)
    _ ≤ _ :=by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have h:=(B.zone_mem _ _ _).mp hj
        exact mem_erase.mpr ⟨by rintro rfl;omega,mem_univ _⟩
      · intros;omega

end

end Torus.Chain
