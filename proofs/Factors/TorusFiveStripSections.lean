import TorusFiveStripPlane
import TorusAll
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

theorem prime_unique (odd : 2<q) {g : Fin (2*q)→Point} (h : Cap q (q^2) g)
    {i j} (x : col q (g i)=col q (g j)) (y : low q (g i)=low q (g j)) : i=j := by
  have H : Pencil.heightIndex q 1 = 2 := by
    rw [Pencil.heightIndex,pow_one,formula_odd_prime q (Tree.prime q) odd,
      Nat.factorization_pow_self (Tree.prime q)]
  have res := @Sheets.unique q 1 _
  rw [H,pow_one] at res
  exact res (by decide) h x y

theorem prime_send {g : Fin (2*q)→Point} (h : Cap q (q^2) g)
    (i) (x : Q) : ∃ j, col q (g j)=x ∧ low q (g j)=low q (g i) := by
  have move := @Shear.match_row q 1 (q^2)
  rw [pow_one,pow_one] at move
  obtain ⟨j,hj,ej⟩ := move (f:=g) (Tree.prime q) h i x.val (j:=0) (by decide) (by simp)
  refine ⟨j,?_,?_⟩
  · have eq := (ZMod.intCast_eq_intCast_iff x.val (g j).1 q).mpr (Int.modEq_iff_dvd.mpr hj)
    simpa [col] using eq.symm
  exact Eq.symm ((ZMod.intCast_eq_intCast_iff _ _ q).mpr (Int.modEq_iff_dvd.mpr (by simpa using ej)))

theorem Grid.in_slice (h : Grid q p f) (t c : P) :
    ∃ e : Fin (2*q) ≃ ↥(slice f t c), Cap q (q^2) (fun i => f (e i)) := by
  let e := (equivFinOfCardEq (h.size_slice t c)).symm
  have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
  have eq (i) := (mem_filter.mp (e i).property).2
  exact ⟨e,fun i j k ij ik jk L =>
    h.avoid _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk) L
      (through ((eq j).trans (eq i).symm) ((eq k).trans (eq i).symm))⟩

theorem Grid.unique (h : Grid q p f) {i j : I} {t : P}
    (x : col q (f i)=col q (f j)) (u : low q (f i)=low q (f j))
    (r : shear t (f i)=shear t (f j)) : i=j := by
  obtain ⟨e,cap⟩ := h.in_slice t (shear t (f j))
  obtain ⟨a,ha⟩ := e.surjective ⟨i,mem_filter.mpr ⟨mem_univ _,r⟩⟩
  obtain ⟨b,hb⟩ := e.surjective ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have ea : (e a).val=i := congrArg Subtype.val ha
  have eb : (e b).val=j := congrArg Subtype.val hb
  have eq := prime_unique h.left cap (i:=a) (j:=b) (by rw [ea,eb]; exact x) (by rw [ea,eb]; exact u)
  exact ea.symm.trans ((congrArg (fun k => (e k).val) eq).trans eb)

theorem Grid.send (h : Grid q p f) (i : I) (t : P) (x : Q) :
    ∃ j, col q (f j)=x ∧ low q (f j)=low q (f i) ∧ shear t (f j)=shear t (f i) := by
  obtain ⟨e,cap⟩ := h.in_slice t (shear t (f i))
  obtain ⟨a,ha⟩ := e.surjective ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have ea : (e a).val=i := congrArg Subtype.val ha
  obtain ⟨b,hb,ub⟩ := prime_send cap a x
  exact ⟨_,hb,by rw [ea] at ub;exact ub,(mem_filter.mp (e b).property).2⟩

#print axioms Grid.unique
#print axioms Grid.send
end Torus.Strips
