import TorusFiveAxleFork
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem token_one (U V:ℤ) (e:(2:ℤ)∣U) (g:(2:ℤ)∣V) (ne:¬(4:ℤ)∣V-U) :
    token 1 U+token 1 V=1 := by
  simp only [token,Exact,Nat.cast_ofNat,pow_one,show (2:ℤ)^(1+1)=4 by decide]
  split_ifs <;> omega

theorem BinaryFork.zero_next (h:BinaryFork a n z) (i:ZMod 2) (hx:x<2^(a+1)) :
    load (a+1) 1 bit (child z i) x=0 := by
  obtain ⟨l,li⟩ := exists_ne i
  have g:=h.mid _ (put_lt i hx)
  have st (j:ZMod 2) (y:ℕ) (hy:y<2^a) :
      (2:ℤ)^(1+1)∣z (put l (put j y))-z (put l (put j 0)) :=
    (by decide:(2:ℤ)^(1+1)∣8).trans (h.steady l j hy)
  rw [load_step h.ok.lip,cross_stable_pair (a:=a) li st,←mul_add] at g
  have alt := h.alternates l
  have M (x y:ℕ) (px:x<2^(a+2)) (py:y<2^(a+2)) : (2:ℤ)∣z y-z x := h.flat _ px _ py
  have t := token_one _ _ (M _ _ (put_lt i hx) (put_lt l (put_lt (0:ZMod 2) (by positivity:0<2^a))))
    (M _ _ (put_lt i hx) (put_lt l (put_lt bit (by positivity:0<2^a)))) (by
      rw [sub_sub_sub_cancel_right]
      exact alt)
  rw [t,mul_one] at g
  omega

theorem BinaryFork.inner (h:BinaryFork a n z) (i:ZMod 2) (hx:x<2^(a+1)) :
    2^a∣load (a+1) 2 bit (child z i) x := by
  have g := h.ok.subtree i
  have diff (j l:ZMod 2) (li:l≠j) (y r:ℕ) (hy:y<2^a) (hr:r<2^a) :
      ¬(2:ℤ)∣child z i (put l r)-child z i (put j y) := by
    intro d
    have e (b:ZMod 2) (s:ℕ) (hs:s<2^a) :
        (2:ℤ)∣child z i (put b s)-child z i (put b 0) := by
      apply g.lip (i:=1)
      rw [dx,pow_one]
      exact dvd_mul_right _ _
    have h1 := e l r hr
    have h2 := e j y hy
    have act := h.alternates i
    rw [dy h.ok.lip] at act
    norm_num at act
    rcases (by decide : ∀ j l:ZMod 2, l≠j → j=0 ∧ l=1 ∨ j=1 ∧ l=0) j l li with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [put_zero,ZMod.val_zero,ZMod.val_one] at h1 h2 <;> omega
  obtain ⟨j,y,hy,rfl⟩ := breakdown hx
  have off (r:ℕ) (hr:r<2^a) : load a 1 bit (child (child z i) j) r=0 := by
    have e:=h.zero_next i (put_lt j hr)
    rw [load_step g.lip] at e
    omega
  obtain ⟨l,li⟩ := exists_ne j
  have q := no_second g.lip g.free (h.active i) j
  have zero : cross a 2 bit (child z i) j y=0 := by
    rw [cross_other li]
    apply sum_eq_zero
    intro r hr
    exact ite_eq_right (fun k => diff j l li y r hy (mem_range.mp hr)
      ((dvd_pow_self _ (by decide:2≠0)).trans k.1))
  rw [load_step g.lip,zero,zero_add]
  exact (g.subtree j).double_valence q off hy

#print axioms BinaryFork.zero_next
#print axioms BinaryFork.inner
end Torus.Pencil
