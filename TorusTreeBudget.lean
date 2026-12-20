import TorusTreeRays

/-! Combined charge over all direction classes. -/
namespace Torus.Tree
open Finset
variable {p a d j k x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

private theorem pick (p a : ℕ) (w : ℤ) :
    ∃ d < a+1, ∃ t : ℤ, w = (p:ℤ)^d*t ∧ (¬ (p:ℤ) ∣ t ∨ d+1 = a+1) := by
  induction a generalizing w with
  | zero => exact ⟨0,by decide,w,by simp,Or.inr rfl⟩
  | succ a ih =>
    by_cases h : (p:ℤ) ∣ w
    · obtain ⟨v,rfl⟩ := h
      obtain ⟨d,lt,t,eq,rest⟩ := ih v
      exact ⟨d+1,by omega,t,by rw [eq,pow_succ',mul_assoc],rest.imp_right (fun e => by omega)⟩
    exact ⟨0,by omega,w,by simp,Or.inl h⟩

theorem some_class {X Z : ℤ} (he : Exact p j X) (hz : (p:ℤ)^j ∣ Z) (a : ℕ) :
    ∃ w ∈ Allowed p (a+1), matchAt p w.1 j w.2 X Z := by
  obtain ⟨u,eu⟩ := he.1
  have hn : (u : ZMod p) ≠ 0 := by
    intro h
    apply he.2
    rw [eu,pow_succ]
    apply mul_dvd_mul_left
    rw [← Int.modEq_zero_iff_dvd,← ZMod.intCast_eq_intCast_iff,Int.cast_zero]
    exact h
  obtain ⟨v,rfl⟩ := hz
  obtain ⟨d,lt,t,et,rest⟩ := pick p a v
  let r : ZMod p := t/u
  have e : (t:ℤ) ≡ (r.val:ℤ)*u [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ _ hn).symm
  refine ⟨(d,r),allowed_iff.mpr ⟨lt,?_⟩,?_⟩
  · rcases rest with nt|last
    · left
      apply div_ne_zero _ hn
      intro h
      apply nt
      rw [← Int.modEq_zero_iff_dvd,← ZMod.intCast_eq_intCast_iff,Int.cast_zero]
      exact h
    exact Or.inr last
  · change matchAt p d j r X _
    rw [matchAt,eu,et,show j+1+d=j+d+1 by omega,pow_succ,pow_add,
      ← mul_assoc,show (p:ℤ)^d*r.val*(p^j*u) = p^j*p^d*(r.val*u) by ring]
    exact e.mul_left'

theorem cost_le (hz : Lip p z) (a x y : ℕ) :
    (∑ j ∈ range (a+1), if Exact p j ((y:ℤ)-x) then p^j else 0) ≤
    ∑ w ∈ Allowed p (a+1), wt (a+1) w.1 w.2 ((y:ℤ)-x) (z y-z x) := by
  unfold wt
  rw [sum_comm (s:=Allowed p (a+1))]
  apply sum_le_sum
  intro j _
  split
  next h =>
    obtain ⟨w,hw,hm⟩ := some_class h (hz h.1) a
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hw)
    simp only [h,hm,and_self,↓reduceIte,le_refl]
  · exact Nat.zero_le _

theorem residue_size (hj : j ≤ a) (x : ℕ) :
    ((range (p^a)).filter fun y : ℕ => (p:ℤ)^j ∣ (y:ℤ)-x).card = p^(a-j) := by
  let q := p^(a-j)
  have he (y : ℕ) : (p:ℤ)^j ∣ (y:ℤ)-x ↔ (x:ℤ)*q ≡ (y:ℤ)*q [ZMOD (p^a:ℕ)] := by
    have e : (↑(p^a:ℕ):ℤ) = (p:ℤ)^j*q := by
      rw [Nat.cast_pow,show (q:ℤ)=(p:ℤ)^(a-j) from Nat.cast_pow _ _,← pow_add,
        Nat.add_sub_of_le hj]
    rw [Int.modEq_iff_dvd,← sub_mul,e,Int.mul_dvd_mul_iff_right
      (Int.natCast_ne_zero.mpr (Nat.pow_pos (prime p).pos).ne')]
  rw [card_filter]
  simp_rw [he]
  rw [sum_range,← Shear.hits,Shear.hits_eq (Nat.pow_pos (prime p).pos),
    Int.gcd_natCast_natCast,Nat.gcd_eq_left (show q ∣ p^a from pow_dvd_pow _ (Nat.sub_le a j)),
    ite_eq_left (dvd_mul_left _ _)]

theorem count_exact (hj : j < a+1) (x : ℕ) :
    (∑ y ∈ range (p^(a+1)), if Exact p j ((y:ℤ)-x) then p^j else 0) = (p-1)*p^a := by
  let s := (range (p^(a+1))).filter fun y : ℕ => (p:ℤ)^j ∣ (y:ℤ)-x
  have eq : ((range (p^(a+1))).filter fun y : ℕ => Exact p j ((y:ℤ)-x)) =
      s.filter fun y : ℕ => ¬(p:ℤ)^(j+1) ∣ (y:ℤ)-x := by simp [s,Exact,filter_filter]
  have sub : s.filter (fun y : ℕ => (p:ℤ)^(j+1) ∣ (y:ℤ)-x) =
      (range (p^(a+1))).filter fun y : ℕ => (p:ℤ)^(j+1) ∣ (y:ℤ)-x := by
    ext y
    simp only [s, filter_filter, mem_filter]
    exact and_congr_right (fun _ => ⟨And.right,fun d => ⟨(pow_dvd_pow _ (Nat.le_succ j)).trans d,d⟩⟩)
  have sum := card_filter_add_card_filter_not (s:=s)
    (fun y : ℕ => (p:ℤ)^(j+1) ∣ (y:ℤ)-x)
  have ct : s.card = p^(a+1-j) := residue_size hj.le x
  rw [sub,ct,residue_size hj] at sum
  rw [← sum_filter,eq,sum_const,smul_eq_mul,Nat.eq_sub_of_add_eq' sum,
    Nat.sub_mul,Nat.pow_sub_mul_pow _ hj.le,show a+1-(j+1)=a-j by omega,
    Nat.pow_sub_mul_pow _ (by omega : j ≤ a),Nat.sub_mul,one_mul,pow_succ']

theorem total (hz : Lip p z) (a x : ℕ) :
    (a+1)*(p-1)*p^a ≤ ∑ w ∈ Allowed p (a+1), load (a+1) w.1 w.2 z x := by
  unfold load
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum (fun y _ => cost_le hz a x y))
  rw [sum_comm]
  have e := sum_congr (rfl : range (a+1) = range (a+1))
    (fun j hj => count_exact (p:=p) (mem_range.mp hj) x)
  rw [e,sum_const,card_range,smul_eq_mul,mul_assoc]

def test (p : ℕ) [Fact p.Prime] : Finset (ℕ × ZMod p) :=
  insert (1,1) ({0} ×ˢ units p)

theorem test_card (p : ℕ) [Fact p.Prime] : (test p).card = p := by
  rw [test,card_insert_of_notMem (by simp),card_product,card_singleton,one_mul,units_card]
  have := (prime p).pos
  omega

theorem test_sub (p a : ℕ) [Fact p.Prime] : test p ⊆ Allowed p (a+2) := by
  rintro ⟨i,r⟩ h
  simp only [test,mem_insert,Prod.mk.injEq,mem_product,mem_singleton,mem_units] at h
  rw [allowed_iff]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,ne⟩
  · exact ⟨by omega,Or.inl one_ne_zero⟩
  · exact ⟨by omega,Or.inl ne⟩

theorem reserved (hz : Graph p (a+2) z) (hx : x < p^(a+2)) :
    (p-1)*p^(a+1) ≤ useU p (a+2) z x + load (a+2) 1 (1:ZMod p) z x := by
  let f (w : ℕ × ZMod p) := load (a+2) w.1 w.2 z x
  have sub := test_sub p a
  have lo : (a+2)*(p-1)*p^(a+1) ≤ ∑ w ∈ Allowed p (a+2), f w := total hz.lip (a+1) x
  have ub : (∑ w ∈ Allowed p (a+2) \ test p, f w) ≤
      (Allowed p (a+2) \ test p).card * p^(a+1) := by
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s:=Allowed p (a+2) \ test p) (f:=f) (g:=fun _ => p^(a+1))
        (fun w hw => load_bound hz hx (mem_sdiff.mp hw).1)
  have size := card_sdiff_add_card_eq_card sub
  rw [test_card,allowed_size (by omega)] at size
  have eq : ((Allowed p (a+2) \ test p).card + (p-1))*p^(a+1) =
      (a+2)*(p-1)*p^(a+1) := by
    have := (prime p).pos
    exact congrArg (· * p^(a+1)) (by omega)
  rw [add_mul] at eq
  have test_sum : ∑ w ∈ test p, f w = load (a+2) 1 (1:ZMod p) z x + useU p (a+2) z x := by
    rw [test,sum_insert (by simp),sum_product,sum_singleton]
    rfl
  rw [← sum_sdiff sub,test_sum] at lo
  omega

theorem budget (hz : Graph p (a+2) z) : Budget p (a+2) 0 z := by
  have v (x) (hx : x < p^(a+2)) : load (a+2) 1 (1:ZMod p) z x ≤ p^(a+1) :=
    load_bound hz hx (allowed_iff.mpr ⟨by omega,Or.inl one_ne_zero⟩)
  refine ⟨⟨hz.lip,by simp,?_,?_⟩,?_,?_⟩
  · intro x hx r hr
    rw [ite_eq_left hr]
    exact load_bound hz hx (allowed_iff.mpr ⟨by omega,Or.inl (mem_units.mp hr)⟩)
  · intro x hx
    rw [units_card]
    exact (reserved hz hx).trans (Nat.add_le_add_left (v x hx) _)
  · intro x hx
    rw [zero_mul,add_zero]
    exact v x hx
  · intro x hx
    rw [zero_mul,add_zero]
    exact reserved hz hx

#print axioms budget

end Torus.Tree
