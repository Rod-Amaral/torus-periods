import TorusFiveAxleDown
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem full_residue {b:ℤ} {T:Fin (2^(a+1))→ℕ}
    (lt:∀ j,T j<2^(a+3)) (same:∀ j,(4:ℤ)∣(T j:ℤ)-b)
    (inj:Function.Injective T) (eq:(4:ℤ)∣(t:ℤ)-b) :
    ∃ j,(T j:ℤ)≡t [ZMOD (2:ℤ)^(a+3)] := by
  have pow : 2^(a+3)=4*(2:ℕ)^(a+1) := by rw [pow_succ' _ (a+2),pow_succ' _ (a+1)];ring
  let F : Fin (2^(a+1))→Fin (2^(a+1)) := fun j => ⟨T j/4,by
    have q:=lt j
    rw [pow] at q
    omega⟩
  have one : Function.Injective F := by
    intro x y g
    have e : T x/4=T y/4 := congrArg Fin.val g
    have u:=same x
    have v:=same y
    apply inj
    omega
  let s:=t%2^(a+3)
  have bd:s<2^(a+3):=Nat.mod_lt _ (by positivity)
  have q : (s:ℤ)≡t [ZMOD (2:ℤ)^(a+3)] := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr (Nat.mod_modEq t (2^(a+3)))
  have g : (4:ℤ)∣(t:ℤ)-s := Int.modEq_iff_dvd.mp (q.of_dvd (pow_dvd_pow _ (by omega:2≤a+3)))
  rw [pow] at bd
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective one ⟨s/4,by omega⟩
  have e : T j/4=s/4 := congrArg Fin.val hj
  have u := same j
  have w : T j=s := by omega
  exact ⟨j,by rw [w];exact q⟩

theorem partner.move_slope (p:partner 2 a 1 t z x y) (e:(t:ℤ)≡s [ZMOD (2:ℤ)^a]) :
    partner 2 a 1 s z x y := by
  refine ⟨p.1, p.2.trans ?_⟩
  rw [Nat.cast_ofNat,pow_one,pow_succ']
  exact Int.ModEq.mul_right _ e.mul_left'

theorem partner.same (h:Feasible 2 a n z) (hx:x<2^a) (ht:(t:ZMod 2)≠0)
    (hy:y<2^a) (hk:k<2^a) (p:partner 2 a 1 t z x y) (q:partner 2 a 1 t z x k) :
    y=k := by
  have lim:=unique (d:=1) h.free hx ht
  rw [←card_filter] at lim
  exact card_le_one.mp lim y (mem_filter.mpr ⟨mem_range.mpr hy,p⟩) k
    (mem_filter.mpr ⟨mem_range.mpr hk,q⟩)

#print axioms full_residue
#print axioms partner.same
end Torus.Pencil
