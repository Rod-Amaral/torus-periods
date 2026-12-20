import TorusFiveSheet

/-! A nonzero direction between distinct blocks has only 25 possible lifts. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

def line (x h s : K) := univ.filter fun u : I =>
  (u.val:K) ≠ x ∧ P.A u=h+s*((u.val:K)-x)

theorem mem_line : u ∈ P.line x h s ↔
    (u.val:K) ≠ x ∧ P.A u=h+s*((u.val:K)-x) := by simp [line]

theorem reaches (e : (u.val:K)=x) (f : P.A u=h)
    (diff : (v.val:K) ≠ x) (q : P.A v=h+s*((v.val:K)-x)) :
    ∃ t : I, (t.val:K)=s ∧ fits 5 3 2 t.val ((v.val:ℤ)-u.val)
      (((T v).val:ℤ)-(T u).val) := by
  let d := (v.val:ℤ)-u.val
  have E : (d:K)=(v.val:K)-x := by simp [d,e]
  have un : (d:K) ≠ 0 := by rw [E];exact sub_ne_zero.mpr diff
  have val : ((P.Z v-P.Z u:ℤ):K)=s*d := by
    rw [Int.cast_sub,E]
    change P.A v-P.A u=_
    rw [q,f,add_sub_cancel_left]
  obtain ⟨t,ht,eq⟩ := lift_ratio un val
  refine ⟨t,ht,?_⟩
  rw [P.code,P.code,add_sub_add_left_eq_sub,← mul_sub,fits]
  change 25*(P.Z v-P.Z u) ≡ 25*t.val*d [ZMOD (5:ℤ)^5]
  rw [mul_assoc,show (5:ℤ)^5=25*5^3 by decide]
  exact eq.mul_left'

theorem capacity (ht : Valid T) (p : P.has x h) (V D : Finset I)
    (sub : ∀ v ∈ V, (v.val:K) ≠ x ∧ ∃ s ≠ 0, P.A v=h+s*((v.val:K)-x) ∧
        ∀ t : I, (t.val:K)=s → t ∈ D) : V.card ≤ D.card := by
  obtain ⟨u,e,f⟩ := p
  have pick (v : I) (hv : v ∈ V) : ∃ t ∈ D, ¬ 5 ∣ t.val ∧
      fits 5 3 2 t.val ((v.val:ℤ)-u.val) (((T v).val:ℤ)-(T u).val) := by
    obtain ⟨diff,s,sn,q,w⟩ := sub v hv
    obtain ⟨t,et,r⟩ := P.reaches e f diff q
    exact ⟨t,w t et,fun a => sn (et.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr a)),r⟩
  choose! t m n yes using pick
  have ne (v : I) (hv : v ∈ V) : u ≠ v := fun eq => (sub v hv).1 (eq ▸ e)
  have inj : Set.InjOn t ↑V := by
    intro v hv w hw eq
    by_contra vw
    exact ht.2 u v w (ne v hv) (ne w hw) vw ⟨2,by decide⟩ (t v) (Or.inl (n v hv))
      (yes v hv) (by rw [eq];exact yes w hw)
  rw [← card_image_iff.mpr inj]
  exact card_le_card (image_subset_iff.mpr m)

theorem line_bound (ht : Valid T) (p : P.has x h) (sn : s ≠ 0) : (P.line x h s).card ≤ 25 := by
  let D (s : K) := univ.filter fun t : I => (t.val:K)=s
  have num : ∀ r : K, (D r).card=25 := by unfold D;decide +kernel
  rw [← num s]
  apply P.capacity ht p
  intro v hv
  obtain ⟨diff,q⟩ := P.mem_line.mp hv
  exact ⟨diff,s,sn,q,fun _ e => mem_filter.mpr ⟨mem_univ _,e⟩⟩

#print axioms line_bound
end Torus.Five.Profile.Sheet
