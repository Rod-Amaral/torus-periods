import TorusTreeParent

/-! A class of slopes has p^(a-1) lifts. Each lift admits at most one
partner through a given point of a cap. -/
namespace Torus.Tree
open Finset
variable {p a d j x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {r : ZMod p}

def pt (p : ℕ) (z : ℕ → ℤ) (x : ℕ) : Point := (x,(p:ℤ)*z x)

structure Graph (p a : ℕ) (z : ℕ → ℤ) : Prop where
  lip : Lip p z
  cap : ∀ i < p^a, ∀ j < p^a, ∀ k < p^a, i ≠ j → i ≠ k → j ≠ k →
    ¬Line (p^a) (p^(2*a)) (pt p z i) (pt p z j) (pt p z k)

def Allowed (p a : ℕ) [Fact p.Prime] : Finset (ℕ × ZMod p) :=
  ((range a) ×ˢ (univ : Finset (ZMod p))).filter (fun u => u.2 ≠ 0 ∨ u.1+1 = a)

theorem allowed_iff : (d,r) ∈ Allowed p a ↔ d < a ∧ (r ≠ 0 ∨ d+1=a) := by
  simp [Allowed]

theorem allowed_size (ha : 0 < a) : (Allowed p a).card = a*(p-1)+1 := by
  have eq : Allowed p a = insert (a-1,0) (range a ×ˢ units p) := by
    ext ⟨i,u⟩
    rw [allowed_iff, mem_insert,mem_product,mem_range,mem_units,Prod.mk.injEq]
    by_cases h : u = 0 <;> simp [h]
    omega
  rw [eq,card_insert_of_notMem (by simp),card_product,card_range,units_card]

def fits (p a d t : ℕ) (X Z : ℤ) :=
  Z ≡ (p:ℤ)^d*t*X [ZMOD (p:ℤ)^(a+d)]
instance (p a d t : ℕ) (X Z : ℤ) : Decidable (fits p a d t X Z) := by
  unfold fits; infer_instance

def partner (p a d t : ℕ) (z : ℕ → ℤ) (x y : ℕ) :=
  x ≠ y ∧ fits p a d t ((y:ℤ)-x) (z y-z x)
instance (p a d t : ℕ) (z : ℕ → ℤ) (x y : ℕ) : Decidable (partner p a d t z x y) := by
  unfold partner; infer_instance

theorem solve {X Z : ℤ} {t : ℕ} (h : fits p a d t X Z) :
    ∃ b, Z = (p:ℤ)^d*b ∧ b ≡ (t:ℤ)*X [ZMOD (p:ℤ)^a] := by
  rw [fits,mul_assoc,add_comm a,pow_add] at h
  have hd := (h.of_mul_right _).dvd_iff.mpr (dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := hd
  rw [hb] at h
  exact ⟨b,hb,Int.ModEq.mul_left_cancel'
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)) h⟩

theorem inv {t : ℕ} (ht : (t : ZMod p) ≠ 0) (a : ℕ) :
    ∃ u : ℤ, (t:ℤ)*u ≡ 1 [ZMOD (p:ℤ)^a] := by
  have nd : ¬ (p:ℤ) ∣ t := by
    intro h
    exact ht ((ZMod.natCast_eq_zero_iff _ _).mpr (Int.ofNat_dvd.mp h))
  by_cases ha : a = 0
  · subst a; exact ⟨0,by simp [Int.ModEq]⟩
  have gcd := Shear.gcd_at (prime p) (a:=a) (x:=t) (j:=0) (by omega)
    (by simp) (by simpa using nd)
  rw [Nat.cast_pow,pow_zero] at gcd
  refine ⟨(t:ℤ).gcdA ((p:ℤ)^a),?_⟩
  rw [Int.modEq_iff_dvd]
  have e := Int.gcd_eq_gcd_ab (t:ℤ) ((p:ℤ)^a)
  rw [gcd,Nat.cast_one] at e
  rw [e,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem one_partner (hz : Graph p a z) (hx : x < p^a)
    {t : ℕ} (ht : (t:ZMod p) ≠ 0 ∨ d+1=a) :
    (∑ y ∈ range (p^a), if partner p a d t z x y then 1 else 0 : ℕ) ≤ 1 := by
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,xi,fi⟩ := mem_filter.mp hi
  obtain ⟨hj,xj,fj⟩ := mem_filter.mp hj
  by_contra ne
  apply hz.cap x hx i (mem_range.mp hi) j (mem_range.mp hj) xi xj ne
  rcases ht with unit|last
  · obtain ⟨u,hu⟩ := inv unit a
    have line {w : ℕ} (fw : fits p a d t ((w:ℤ)-x) (z w-z x)) :
        ∃ b : ℤ, (w:ℤ)-x ≡ b*u [ZMOD (p^a : ℕ)] ∧
          (p:ℤ)*z w-p*z x = b*(p:ℤ)^(d+1) := by
      obtain ⟨b,hb,eq⟩ := solve fw
      refine ⟨b,?_,?_⟩
      · rw [Nat.cast_pow]
        apply Int.ModEq.trans _ (eq.mul_right u).symm
        rw [mul_right_comm]
        simpa using hu.symm.mul_right ((w:ℤ)-x)
      · rw [← mul_sub,hb,pow_succ]; ring
    obtain ⟨b,bx,by'⟩ := line fi
    obtain ⟨c,cx,cy⟩ := line fj
    exact ⟨b,c,u,(p:ℤ)^(d+1),bx,by dsimp [pt]; rw [by'],cx,by dsimp [pt]; rw [cy]⟩
  · have line {w : ℕ} (fw : fits p a d t ((w:ℤ)-x) (z w-z x)) :
        (p:ℤ)*z w-p*z x ≡ ((w:ℤ)-x)*((p:ℤ)^(d+1)*t) [ZMOD (p^(2*a) : ℕ)] := by
      rw [Nat.cast_pow,show 2*a=a+d+1 by omega,pow_succ' _ (a+d),← mul_sub,
        show ((w:ℤ)-x)*((p:ℤ)^(d+1)*t) = p*(p^d*t*((w:ℤ)-x)) by ring]
      exact Int.ModEq.mul_left' fw
    exact ⟨(i:ℤ)-x,(j:ℤ)-x,1,(p:ℤ)^(d+1)*t,by simp [pt],line fi,by simp [pt],line fj⟩

theorem match_res {X Z : ℤ} {t : ℕ} (hj : j < a) (he : Exact p j X)
    (h : matchAt p d j r X Z) (f : fits p a d t X Z) : (t:ZMod p) = r := by
  have hn := Int.natCast_ne_zero.mpr (prime p).ne_zero
  have e := (Int.ModEq.symm h).trans (Int.ModEq.of_dvd
    (pow_dvd_pow _ (Nat.add_le_add_right hj d)) f)
  obtain ⟨b,hb⟩ := he.1
  have nb : ¬(p:ℤ) ∣ b := by
    intro w
    apply he.2
    rw [hb,pow_succ]
    exact mul_dvd_mul_left _ w
  rw [Int.modEq_iff_dvd,← sub_mul,← mul_sub,hb,show j+1+d=d+j+1 by omega,
    pow_succ, pow_add,show (p:ℤ)^d*(t-r.val)*(p^j*b) =
      (p^d*p^j)*((t-r.val)*b) by ring] at e
  have dt := Int.dvd_of_mul_dvd_mul_left
    (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn)) e
  have ht := ((Nat.prime_iff_prime_int.mp (prime p)).dvd_or_dvd dt).resolve_right nb
  rw [← Int.modEq_iff_dvd,← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val] at ht
  exact ht.symm

theorem hits_class {X Z : ℤ} (hj : j < a) (he : Exact p j X)
    (h : matchAt p d j r X Z) :
    (∑ t ∈ range (p^a), if fits p a d t X Z then 1 else 0 : ℕ) = p^j := by
  have hn := Int.natCast_ne_zero.mpr (prime p).ne_zero
  obtain ⟨v,hv,eq⟩ := solve (a:=j+1) (p:=p) (t:=r.val) (d:=d) h
  have hd : (p:ℤ)^j ∣ v :=
    (eq.of_dvd (pow_dvd_pow _ (Nat.le_succ j))).dvd_iff.mpr (dvd_mul_of_dvd_right he.1 _)
  have iff (t : ℕ) : fits p a d t X Z ↔ v ≡ (t:ℤ)*X [ZMOD (p^a:ℕ)] := by
    rw [fits,hv,add_comm a,pow_add,mul_assoc,Nat.cast_pow]
    exact ⟨Int.ModEq.mul_left_cancel' (pow_ne_zero _ hn),fun g => g.mul_left'⟩
  simp_rw [iff]
  rw [sum_range,← Shear.hits,Shear.hits_eq (Nat.pow_pos (prime p).pos),
    Shear.gcd_at (prime p) hj he.1 he.2, Nat.cast_pow,ite_eq_left hd]

theorem charged (_hx : x < p^(a+1)) (_hy : y < p^(a+1))
    (d : ℕ) (r : ZMod p) (z : ℕ → ℤ) :
    wt (a+1) d r ((y:ℤ)-x) (z y-z x) ≤
      ∑ t ∈ range (p^a), if partner p (a+1) d (put r t) z x y then 1 else 0 := by
  by_cases ex : ∃ j < a+1, Exact p j ((y:ℤ)-x)
  · obtain ⟨j,hj,h⟩ := ex
    rw [wt_exact _ _ hj h]
    split
    next hm =>
      have ne : x ≠ y := by rintro rfl; exact h.2 (by simp)
      rw [← hits_class hj h hm,sum_digits]
      rw [sum_eq_single_of_mem r (mem_univ _)]
      · simp [partner,ne]
      intro l _ hl
      apply sum_eq_zero
      intro t _
      split
      next f => exact (hl ((put_cast l t).symm.trans (match_res hj h hm f))).elim
      · rfl
    · exact Nat.zero_le _
  · unfold wt
    rw [sum_eq_zero]
    · exact Nat.zero_le _
    intro k hk
    exact ite_eq_right (fun g => ex ⟨k,mem_range.mp hk,g.1⟩)

theorem load_bound (hz : Graph p (a+1) z) (hx : x < p^(a+1))
    (h : (d,r) ∈ Allowed p (a+1)) : load (a+1) d r z x ≤ p^a := by
  unfold load
  apply le_trans (sum_le_sum (fun y hy => charged hx (mem_range.mp hy) d r z))
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun t _ => one_partner (d:=d) (t:=put r t) hz hx
    (by rw [put_cast]; exact (allowed_iff.mp h).2)))
  simp

#print axioms load_bound

end Torus.Tree
