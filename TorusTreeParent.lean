import TorusTreeUnit

/-! The projection one digit beyond a constant first output. -/
namespace Torus.Tree
open Finset Square

variable {p a e : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

def line (p : ℕ) (z : ℕ → ℤ) (u : ZMod p × ZMod p) :=
  next p z u.1 u.2 - u.1

def cell (p : ℕ) (z : ℕ → ℤ) (u : ZMod p × ZMod p) :=
  (u.1,next p z u.1 u.2)

theorem line_of_cell (p : ℕ) (z : ℕ → ℤ) (u v : ZMod p × ZMod p)
    (h : cell p z u = cell p z v) : line p z u = line p z v :=
  congrArg (fun q : ZMod p × ZMod p => q.2-q.1) h

theorem cell_size (p : ℕ) [Fact p.Prime] (z : ℕ → ℤ) (i j : ZMod p) :
    (part (cell p z) (i,j)).card = (part (next p z i) j).card := by
  have eq : part (cell p z) (i,j) = {i} ×ˢ part (next p z i) j := by
    ext ⟨l,k⟩
    by_cases h : l = i
    · simp [cell,h]
    · simp [cell,h,Ne.symm h]
  rw [eq,card_product,card_singleton,one_mul]

theorem near_size (hn : ¬Active (root p z)) (i j : ZMod p) :
    (part (line p z) (i,j)).card =
    near p z i j + (part (cell p z) (i,j)).card := by
  have eq : ∀ l, root p z l = root p z i := fun l => Classical.byContradiction (fun he => hn ⟨l,i,he⟩)
  have byrow (l k : ZMod p) : (if line p z (l,k) = line p z (i,j) then 1 else 0 : ℕ) =
      (if l ≠ i ∧ root p z l = root p z i ∧ next p z l k - l = next p z i j - i then 1 else 0) +
      (if cell p z (l,k) = cell p z (i,j) then 1 else 0) := by
    by_cases h : l = i
    · simp [line,cell,h]
    · simp [line,cell,h,eq l]; rfl
  unfold part near
  rw [card_filter,card_filter,← univ_product_univ, sum_product,sum_product]
  simp_rw [byrow,sum_add_distrib]

theorem doubles (ho : 2 < p)
    (h : ∀ i : ZMod p, Tight (a+1) (child z i) (units p))
    (act : ∀ i : ZMod p, Active (next p z i)) :
    (repeated (cell p z)).card = p*(p-1) := by
  have he (i : ZMod p) := arc_repeats ho (next p z i) (node_arc (h i) (act i))
  unfold repeated at *
  simp_rw [card_filter] at he ⊢
  rw [← univ_product_univ,sum_product]
  simp_rw [cell_size,he]
  simp [ZMod.card]

theorem near_div (q : ∀ i : ZMod p, ¬Active (next p z i)) (i j : ZMod p) :
    p ∣ near p z i j := by
  unfold near
  apply dvd_sum
  intro l _
  have eq (k : ZMod p) : next p z l k = next p z l 0 := by
    by_contra ne; exact q l ⟨k,0,ne⟩
  have t := sum_congr (rfl : (univ : Finset (ZMod p)) = univ)
    (f:=fun k => if l ≠ i ∧ root p z l = root p z i ∧ next p z l k - l = next p z i j - i
      then (1:ℕ) else 0)
    (g:=fun _ => if l ≠ i ∧ root p z l = root p z i ∧ next p z l 0 - l = next p z i j - i
      then (1:ℕ) else 0) (fun k _ => by rw [eq k])
  rw [t,sum_const,card_univ,ZMod.card,smul_eq_mul]
  exact dvd_mul_right _ _

theorem v_div (hz : Lip p z) (q : ∀ i : ZMod p, Quiet p a (child z i)) (x : ℕ) :
    p^a ∣ load (a+1) 1 (1:ZMod p) z x := by
  induction a generalizing z x with
  | zero => simp
  | succ a ih =>
    let i := (x : ZMod p)
    let j : ZMod p := ((x/p : ℕ) : ZMod p)
    have d := near_div (z:=z)
      (fun r => Quiet.inactive (hz.sub r) (q r)) i j
    have e := next_step hz a i j (x/p/p)
    dsimp only [i,j] at e
    rw [put_self,put_self] at e
    rw [pow_succ']
    rw [e]
    exact dvd_add (mul_dvd_mul d (dvd_refl _))
      (mul_dvd_mul_left _ (ih (hz.sub _) (Quiet.sub (hz.sub _) (q _)) _))

/-- The extra contribution from earlier digits is in units of p^(a-2). -/
structure Budget (p a e : ℕ) [Fact p.Prime] (z : ℕ → ℤ) : Prop where
  tight : Tight a z (units p)
  upper : ∀ x < p^a, load a 1 (1:ZMod p) z x + e*p^(a-2) ≤ p^(a-1)
  lower : ∀ x < p^a, (p-1)*p^(a-1) ≤
    useU p a z x + (load a 1 (1:ZMod p) z x + e*p^(a-2))

theorem use_none (hz : Lip p z) (hn : ¬Active (root p z)) (a x : ℕ) (i : ZMod p) :
    useU p (a+1) z (put i x) = p * useU p a (child z i) x := by
  have he : outside (root p z) i = ∅ :=
    filter_eq_empty_iff.mpr (fun l _ hl => hn ⟨l,i,hl⟩)
  rw [use_step hz,he,card_empty,zero_mul,zero_add]

theorem Budget.sub (h : Budget p (a+3) e z) (hn : ¬Active (root p z))
    (i : ZMod p) (ni : ¬Active (next p z i)) :
    Budget p (a+2) (near p z i 0 + e) (child z i) := by
  have hl : Lip p z := h.tight.lip
  have eq (x : ℕ) : load (a+3) 1 (1:ZMod p) z (put i x) + e*p^(a+3-2) =
      p * (load (a+2) 1 (1:ZMod p) (child z i) x + (near p z i 0 + e)*p^(a+2-2)) := by
    let j := (x : ZMod p)
    have ne : near p z i j = near p z i 0 := by
      have u : next p z i j = next p z i 0 :=
        Classical.byContradiction (fun q => ni ⟨j,0,q⟩)
      unfold near
      rw [u]
    have w := next_step hl (a+1) i j (x/p)
    rw [ne] at w
    unfold j at w
    rw [put_self] at w
    rw [w,show a+3-2=a+1 by omega,Nat.add_sub_cancel,pow_succ]
    ring
  refine ⟨h.tight.inactive_child hn i,?_,?_⟩
  · intro x hx
    have hu := h.upper _ (put_lt i hx)
    rw [eq,show a+3-1=a+2 by omega,pow_succ' _ (a+1)] at hu
    exact Nat.le_of_mul_le_mul_left hu (prime p).pos
  · intro x hx
    have hu := h.lower _ (put_lt i hx)
    rw [eq,use_none hl hn,show a+3-1=a+2 by omega,pow_succ' _ (a+1),
      ← mul_add,mul_left_comm] at hu
    exact Nat.le_of_mul_le_mul_left hu (prime p).pos

theorem projected_bound (h : Budget p (a+2) e z) (hn : ¬Active (root p z))
    (act : ∀ i : ZMod p, Active (next p z i)) (i j : ZMod p) :
    near p z i j + e ≤ p ∧
    ((part (cell p z) (i,j)).card = 2 → near p z i j + e = p ∨ near p z i j + e = 0) := by
  have hl : Lip p z := h.tight.lip
  have ch := h.tight.inactive_child hn i
  have q := below_active ch (act i)
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  have hx := put_lt i (put_lt j pos)
  have up := h.upper _ hx
  have lo := h.lower _ hx
  obtain ⟨t,ht⟩ := v_div ch.lip q (put j 0)
  rw [next_step hl,ht,Nat.add_sub_cancel,show a+2-1=a+1 by omega] at up lo
  have scale : near p z i j * p^a + p * (p^a*t) + e*p^a = (near p z i j + e + p*t)*p^a := by ring
  rw [scale,pow_succ' _ a] at up
  have ub := Nat.le_of_mul_le_mul_right up pos
  refine ⟨by omega,?_⟩
  intro hh
  have c := sizes (next p z i) j
  rw [cell_size] at hh
  have count : (outside (root p (child z i)) j).card + 2 = p := by
    change (outside (next p z i) j).card + 2 = p
    omega
  rw [scale,use_none hl hn,use_step ch.lip,(q j).load_eq pos,mul_zero,add_zero,
    pow_succ' _ a,← mul_assoc,← mul_assoc,← add_mul] at lo
  have lb := Nat.le_of_mul_le_mul_right lo pos
  let g := (outside (root p (child z i)) j).card
  have e1 : (p-1)*p = p*g+p := by
    have h1 : p-1=g+1 := by unfold g; omega
    rw [h1]; ring
  rw [e1] at lb
  unfold g at lb
  by_cases zero : t = 0
  · rw [zero,mul_zero] at lb; omega
  have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero zero)
  omega

theorem inactive_impossible (ho : 2 < p)
    (h : Budget p (a+2) e z) (hn : ¬Active (root p z))
    (act : ∀ i : ZMod p, Active (next p z i)) : False := by
  have ch := h.tight.inactive_child hn
  apply crowded ho (line p z) (cell p z) e (line_of_cell p z)
    (by simp [Fintype.card_prod,ZMod.card]) (doubles ho ch act)
  · rintro ⟨i,j⟩
    rw [cell_size]
    exact (terminal_node (ch i) (act i) (below_active (ch i) (act i))).2 j
  · rintro ⟨i,j⟩
    rw [near_size hn]
    have := (projected_bound h hn act i j).1
    omega
  · rintro ⟨i,j⟩ hij
    have d := (mem_filter.mp hij).2
    have := (projected_bound h hn act i j).2 d
    rw [near_size hn]
    omega

theorem first_active (ho : 2 < p) (h : Budget p (a+2) e z) : Active (root p z) := by
  induction a generalizing e z with
  | zero =>
    by_contra hn
    apply inactive_impossible ho h hn
    intro i
    by_contra hi
    have ch := h.tight.inactive_child hn i
    have q := all_quiet ch.lip hi (fun _ => zero_quiet p _)
    have pos := Nat.pow_pos (prime p).pos (n:=1)
    have lb := ch.low 0 pos
    rw [units_card,q.load_eq pos] at lb
    norm_num at lb
    omega
  | succ a ih =>
    by_contra hn
    apply inactive_impossible ho h hn
    intro i
    by_contra hi
    exact hi (ih (h.sub hn i hi))

#print axioms first_active

end Torus.Tree
