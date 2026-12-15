"""Draw the 12-state instance of Section 6. Requires matplotlib."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

fig, ax = plt.subplots(figsize=(6.4, 1.95))
ax.set_xlim(-0.65, 5.65)
ax.set_ylim(-0.63, 1.63)
ax.axis("off")
for row, stem, first_letter in [(1, "A", 0), (0, "B", 1)]:
    position = (lambda i: i) if row == 1 else (lambda i: 5 - i)
    for i in range(5):
        letter = (first_letter + i) % 2
        left = min(position(i), position(i + 1))
        ax.plot([left + 0.19, left + 0.81], [row, row], color=("#23476b", "#6e5182")[letter], lw=1.55)
        ax.text(left + 0.5, row + 0.12, str(letter), ha="center", va="bottom", fontsize=9)
    for i in range(6):
        root = row == 0 and i == 0
        ax.text(position(i), row, rf"${stem}_{i}$", ha="center", va="center", fontsize=10,
                bbox=dict(boxstyle="round,pad=0.2", facecolor="#e2edf6" if root else "white",
                          edgecolor="#23476b" if root else "#7b848b", linewidth=1.3 if root else 0.8))
for start, target, label, label_pos in [
    ((5, 0.85), (3.07, 0.18), "1", (4.08, 0.58)),
    ((0, 0.15), (0, 0.84), "0", (-0.15, 0.49)),
]:
    ax.annotate("", xy=target, xytext=start, zorder=1,
                arrowprops=dict(arrowstyle="-|>", color="#222222", linestyle="--", lw=1.1))
    ax.text(*label_pos, label, ha="center", va="center", fontsize=9,
            bbox=dict(facecolor="white", edgecolor="none", pad=1))
fig.savefig(Path(__file__).with_name("extremal_n12.pdf"), bbox_inches="tight", pad_inches=.04,
            metadata={"CreationDate": None, "ModDate": None})
