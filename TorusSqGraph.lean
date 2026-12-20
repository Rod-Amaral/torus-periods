import TorusAll

/-! A transversal forced by saturation on a prime-square torus. -/
namespace Torus.Square
open Finset
variable {p : ℕ}

abbrev Ix (p : ℕ) := Fin (p^2)

def x (i : Ix p) : ℤ := i.val
def col (i : Ix p) : ℤ := x i % p
def grp (z : Ix p → ℤ) (i : Ix p) : ℤ := z i % p
def cell (z : Ix p → ℤ) (i : Ix p) : ℤ × ℤ := (col i, z i % (p:ℤ)^2)

theorem col_iff (i j : Ix p) : col j = col i ↔ (p:ℤ) ∣ x j - x i :=
  (eq_comm (a := col j)).trans Int.modEq_iff_dvd

theorem grp_iff (z : Ix p → ℤ) (i j : Ix p) : grp z j = grp z i ↔ (p:ℤ) ∣ z j - z i :=
  (eq_comm (a := grp z j)).trans Int.modEq_iff_dvd

theorem cell_iff (z : Ix p → ℤ) (i j : Ix p) :
    cell z j = cell z i ↔ col j = col i ∧ (p:ℤ)^2 ∣ z j - z i := by
  unfold cell
  rw [Prod.mk.injEq, ← Int.modEq_iff_dvd]
  exact and_congr_right fun _ => eq_comm

theorem x_unique (i j : Ix p) (e : (p:ℤ)^2 ∣ x j - x i) : i = j := by
  rw [← Nat.cast_pow] at e
  exact Fin.ext ((Int.natCast_modEq_iff.mp
    (Int.modEq_iff_dvd.mpr e)).eq_of_lt_of_lt i.isLt j.isLt)

structure Graph (z : Ix p → ℤ) : Prop where
  respects : ∀ i j, col j = col i → grp z j = grp z i
  cap : Cap (p^2) (p^4) fun i => (x i, (p:ℤ) * z i)

/-- Fix a bottom digit of y, and one next digit per column. -/
theorem transversal (hp : p.Prime) {f : Fin (2*p^2) → Point}
    (cap : Cap (p^2) (p^4) f) : ∃ z : Ix p → ℤ, Graph z := by
  let a : Fin (2*p^2) := ⟨0, Nat.mul_pos (by decide) (Nat.pow_pos hp.pos)⟩
  have first (c : ℤ) : ∃ b, (p:ℤ)^2 ∣ (f b).1 - c ∧ (p:ℤ) ∣ (f b).2 - (f a).2 := by
    simpa using Shear.match_row hp cap a c (j:=0) (by decide) (by simp)
  choose b bx by' using first
  have second (i : Ix p) : ∃ r, (p:ℤ)^2 ∣ (f r).1 - x i ∧
      (p:ℤ)^2 ∣ (f r).2 - (f (b (col i))).2 := by
    apply Shear.match_row hp cap (b (col i)) (x i) (j:=1) (by decide)
    rw [pow_one]
    have e : col i ≡ (f (b (col i))).1 [ZMOD p] :=
      Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (bx _))
    exact Int.modEq_iff_dvd.mp ((show x i ≡ col i [ZMOD p] from
      (Int.emod_emod _ _).symm).trans e)
  choose r rx ry using second
  have ex (i : Ix p) : x i ≡ (f (r i)).1 [ZMOD (p^2:ℕ)] := by
    rw [Int.modEq_iff_dvd, Nat.cast_pow]
    exact rx i
  have inj : Function.Injective r := by
    intro i j e
    apply x_unique
    rw [← Nat.cast_pow, ← Int.modEq_iff_dvd]
    exact (ex i).trans (e.symm ▸ (ex j).symm)
  have dy (i : Ix p) : (p:ℤ) ∣ (f (r i)).2 - (f a).2 := by
    simpa only [sub_add_sub_cancel] using dvd_add
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (ry i)) (by' (col i))
  choose z hz using dy
  refine ⟨z,?_,?_⟩
  · intro i j h
    rw [grp_iff]
    apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hp.ne_zero)
    rw [← sq, mul_sub, ← hz, ← hz, sub_sub_sub_cancel_right]
    have ej := ry j
    rw [h] at ej
    simpa only [sub_sub_sub_cancel_right] using dvd_sub ej (ry i)
  · intro i j k ij ik jk
    rintro ⟨u,v,l,t,hi,hj,hk,hl⟩
    change x j - x i ≡ _ [ZMOD _] at hi
    change x k - x i ≡ _ [ZMOD _] at hk
    change (p:ℤ)*z j - (p:ℤ)*z i ≡ _ [ZMOD _] at hj
    change (p:ℤ)*z k - (p:ℤ)*z i ≡ _ [ZMOD _] at hl
    rw [← hz, ← hz, sub_sub_sub_cancel_right] at hj hl
    exact cap _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk)
      ⟨u,v,l,t,((ex j).sub (ex i)).symm.trans hi,hj,((ex k).sub (ex i)).symm.trans hk,hl⟩

section Blocks
variable {α β : Type} [Fintype α] [DecidableEq β]

def part (F : α → β) (i : α) : Finset α := univ.filter fun j => F j = F i

@[simp] theorem mem_part {F : α → β} {i j : α} : j ∈ part F i ↔ F j = F i := by
  simp [part]

theorem same {F : α → β} {i j : α} (e : F j = F i) : part F j = part F i := by
  unfold part
  rw [e]

theorem partition_dvd {S : Finset α} {d : ℕ} (F : α → β)
    (sub : ∀ i ∈ S, part F i ⊆ S) (div : ∀ i ∈ S, d ∣ (part F i).card) : d ∣ S.card := by
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo F (↑S) (↑(S.image F)) from
    fun i hi => mem_image_of_mem F hi)]
  apply dvd_sum
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  have eq : S.filter (fun j => F j = F i) = part F i := by
    ext j
    rw [mem_filter,mem_part]
    exact ⟨And.right, fun e => ⟨sub i hi (mem_part.mpr e), e⟩⟩
  rw [eq]
  exact div i hi

theorem col_size (hp : p.Prime) (i : Ix p) : (part col i).card = p := by
  have e (j : Ix p) : col j = col i ↔
      x i * p ≡ (j.val:ℤ)*p [ZMOD (p^2:ℕ)] := by
    rw [col_iff,Int.modEq_iff_dvd, Nat.cast_pow, ← sub_mul, sq,
      Int.mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hp.ne_zero)]
    rfl
  unfold part
  rw [card_filter]
  simp_rw [e]
  rw [← Shear.hits, Shear.hits_eq (Nat.pow_pos hp.pos)]
  rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left (dvd_pow_self p (by decide : 2 ≠ 0))]
  simp

theorem grp_size {z : Ix p → ℤ} (hp : p.Prime) (hz : Graph z) (i : Ix p) :
    p ∣ (part (grp z) i).card := by
  apply partition_dvd col
  · intro j hj k hk
    exact mem_part.mpr ((hz.respects j k (mem_part.mp hk)).trans (mem_part.mp hj))
  · intro j _
    rw [col_size hp]
end Blocks

variable {z : Ix p → ℤ}

def U (z : Ix p → ℤ) (t i : Ix p) := (x i - x t * z i) % (p:ℤ)^2
def V (z : Ix p → ℤ) (t i : Ix p) := (z i - (p:ℤ) * x t * x i) % (p:ℤ)^3
def W (z : Ix p → ℤ) (t i : Ix p) := (z i - (p:ℤ) * x t * x i) % (p:ℤ)^2

private theorem lin {a b c d t n : ℤ} :
    (b-t*d)%n = (a-t*c)%n ↔ b-a ≡ t*(d-c) [ZMOD n] := by
  rw [eq_comm,show (a-t*c)%n = (b-t*d)%n ↔ a-t*c ≡ b-t*d [ZMOD n] from Iff.rfl,
    Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  rw [show t*(d-c)-(b-a) = -(b-t*d-(a-t*c)) by ring, dvd_neg]

theorem u_iff (z : Ix p → ℤ) (t i j : Ix p) :
    U z t j = U z t i ↔ x j-x i ≡ x t*(z j-z i) [ZMOD (p:ℤ)^2] := lin
theorem v_iff (z : Ix p → ℤ) (t i j : Ix p) :
    V z t j = V z t i ↔ z j-z i ≡ (p:ℤ)*x t*(x j-x i) [ZMOD (p:ℤ)^3] := lin
theorem w_iff (z : Ix p → ℤ) (t i j : Ix p) :
    W z t j = W z t i ↔ z j-z i ≡ (p:ℤ)*x t*(x j-x i) [ZMOD (p:ℤ)^2] := lin

theorem u_bound (hz : Graph z) (t i : Ix p) : (part (U z t) i).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  rw [mem_part] at ha hb hc
  apply hz.cap a b c ab ac bc
  refine ⟨z b-z a,z c-z a,x t,p,?_,?_,?_,?_⟩
  · rw [Nat.cast_pow, mul_comm]
    exact (u_iff z t a b).mp (hb.trans ha.symm)
  · dsimp; rw [← mul_sub,mul_comm]
  · rw [Nat.cast_pow, mul_comm]
    exact (u_iff z t a c).mp (hc.trans ha.symm)
  · dsimp; rw [← mul_sub,mul_comm]

theorem v_bound (hz : Graph z) (t i : Ix p) : (part (V z t) i).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  rw [mem_part] at ha hb hc
  apply hz.cap a b c ab ac bc
  have step (j : Ix p) (e : V z t j = V z t i) :
      (p:ℤ)*z j-p*z a ≡ (x j-x a)*((p:ℤ)^2*x t) [ZMOD (p^4:ℕ)] := by
    rw [Nat.cast_pow,pow_succ',← mul_sub,
      show (x j-x a)*((p:ℤ)^2*x t) = p*(p*x t*(x j-x a)) by ring]
    exact ((v_iff z t a j).mp (e.trans ha.symm)).mul_left'
  exact ⟨x b-x a,x c-x a,1,(p:ℤ)^2*x t,by simp,step b hb,by simp,step c hc⟩

end Torus.Square
