import TorusFiveAxleFork
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem UniformAt.delay (g:UniformAt (a+2) 1 (2^(a+1)) z) (lip:Lip 2 z)
    (b:Prefix 2 (a+3) 2 z) (i:ZMod 2) :
    UniformAt (a+1) 1 (2^a) (child z i) := by
  intro x hx
  have q:=g _ (put_lt i hx)
  rw [load_step lip,before_zero b hx le_rfl,pow_succ'] at q
  rw [zero_add] at q
  exact Nat.eq_of_mul_eq_mul_left (by decide:0<2) q

theorem BinaryFork.equally (w:BinaryFork a n z) (v:Tint 2 (a+2) 1 z f) (A:ZMod 2) :
    groupSize 2 (a+2) f A=2^(a+1) := by
  have each (i:ZMod 2) : groupSize 2 (a+1) (f ∘ put i) A=2^a := by
    have g := w.mid.both (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (Nat.lt_succ_self _))
      v w.ok.lip (v.moves w.move) i
    have u := v.down w.ok.lip i
    have first : First 2 a (f ∘ put i) := by
      intro l y hy
      apply (u.diff (put_lt l hy) (put_lt l (by positivity:0<2^a))).mpr
      apply Lip.sub w.ok.lip i
      rw [dx,pow_one]
      exact dvd_mul_right _ _
    obtain ⟨j,l,ne⟩:=first.shift g
    have li : l≠j := by rintro rfl;exact ne rfl
    have s (r:ZMod 2) : groupSize 2 a ((f ∘ put i) ∘ put r) A=
        if f (put i (put r 0))=A then 2^a else 0 := by
      unfold groupSize
      rw [card_filter]
      simp only [Function.comp_apply]
      apply Eq.trans (b:=∑ _y∈range (2^a), if f (put i (put r 0))=A then 1 else 0)
      · apply sum_congr rfl
        intro y hy
        simp only [show f (put i (put r y))=f (put i (put r 0)) from first r y (mem_range.mp hy)]
      rw [sum_const,card_range,smul_eq_mul]
      split <;> simp
    rw [group_total,two_enum li,sum_pair li.symm,s,s]
    have h := (by decide : ∀ a b c:ZMod 2,a≠b → a=c ∨ b=c) _ _ A ne
    simp only [Function.comp_apply] at h ne
    split_ifs <;> simp_all only [add_zero,zero_add] <;> grind
  rw [group_total,two_enum (one_ne_zero:bit≠0),sum_pair zero_ne_one,each,each,pow_succ',two_mul]

theorem UniformAt.fee (h:Feasible 2 (a+3) n z)
    (g:UniformAt (a+2) 1 (2^(a+1)) z) (b:Prefix 2 (a+3) 2 z)
    (hx:x<2^(a+2)) (hy:y<2^(a+2)) (i:ZMod 2) :
    (2:ℤ)^(a+2)∣(cross (a+2) 2 bit z i y:ℤ)-cross (a+2) 2 bit z i x := by
  obtain ⟨l,li⟩:=exists_ne i
  by_cases same:Prefix 2 (a+2) 2 (child z l)
  · have st (j:ℕ) (hj:j<2^(a+2)) :
        (2:ℤ)^(2+1)∣z (put l j)-z (put l 0) := by
      rw [dy h.lip,pow_succ']
      exact mul_dvd_mul_left _ (same _ (by positivity) _ hj)
    rw [cross_stable li y st,cross_stable li x st,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,←mul_sub]
    exact dvd_mul_right _ _
  have s : BinaryFork a n (child z l) :=
    ⟨h.subtree l,b.down h.lip l,g.delay h.lip b l,same⟩
  obtain ⟨f,v⟩ := b.tint
  have eq (r:ℕ) (hr:r<2^(a+2)) : cross (a+2) 2 bit z i r=2^(a+1) := by
    obtain ⟨C,c⟩:=exists_ne (f (put i r))
    rw [v.cross_group li hr rfl c,s.equally (v.down h.lip l) C]
  rw [eq y hy,eq x hx,sub_self];exact dvd_zero _

#print axioms BinaryFork.equally
#print axioms UniformAt.fee
end Torus.Pencil
