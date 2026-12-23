import TorusFiveArborOrbitRayDuskReserve
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

open Fill (Shade Sync)
variable {d:ℕ} {u w:Fin (d+1)}

def value (d:ℕ) (u:Fin (d+1)):Shade d:=
  if H:u.val=0 then 0 else
    ⟨2^(u.val-1),Nat.pow_lt_pow_right (by decide:1<2) (by omega)⟩

theorem origin (d:ℕ):value d 0=0:=by simp [value]

theorem number (H:u.val≠0):(value d u).val=2^(u.val-1):=by simp [value,H]

theorem positive (H:u.val≠0):(value d u)≠0:=by
  intro E
  have K:=number H
  rw [E,Fin.val_zero] at K
  exact (Nat.ne_of_gt (show 0<2^(u.val-1) by positivity)) K.symm

theorem separate (L:u.val<w.val):¬Sync (value d u) (value d w) 0:=by
  have W:w.val≠0:=by omega
  by_cases Z:u.val=0
  · rw [show u=0 from Fin.ext Z,origin]
    exact fun H=>positive W H.zero.symm
  have A:=(number W)
  have B:=(number Z)
  have T:w.val-1<d+1:=by omega
  intro H
  have V:=(H ⟨w.val-1,T⟩).mpr (by
    simp only [A,Fin.val_zero]
    exact dvd_rfl.modEq_zero_nat)
  change (value d u).val≡0 [MOD 2^(w.val-1)] at V
  rw [B] at V
  have N:2^(u.val-1)<2^(w.val-1):=Nat.pow_lt_pow_right (by decide:1<2) (by omega)
  exact (Nat.ne_of_gt (show 0<2^(u.val-1) by positivity)) (V.eq_of_lt_of_lt N (by positivity))

theorem resolve (S:Sync (value d u) (value d w) 0):u=w:=by
  by_contra D
  rcases Nat.lt_or_gt_of_ne (show u.val≠w.val from fun e=>D (Fin.ext e)) with H|H
  · exact separate H S
  exact separate H S.symm

theorem injective (d:ℕ):Function.Injective (value d):=by
  intro i j E
  exact resolve (by rw [E];exact fun _=>Iff.rfl)

def gaps (d:ℕ):Finset (Shade d):=(univ.image (value d))ᶜ

theorem count (d:ℕ):(gaps d).card=2^d-(d+1):=by
  rw [gaps,card_compl,card_image_of_injective _ (injective d),card_univ]
  simp [Shade]

def top (d:ℕ):Shade d:=value d (Fin.last d)

theorem top_val (H:0<d):(top d).val=2^(d-1):=number (by simp [H.ne'])

theorem top_nonzero (H:0<d):top d≠0:=positive (by simp [H.ne'])

end
end Torus.Duplex.Dusk
