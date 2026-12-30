// Emit one UTF-8 text page per form feed for inventory.py --pages on macOS.
import Foundation
import PDFKit

guard CommandLine.arguments.count == 2,
      let document = PDFDocument(url: URL(fileURLWithPath: CommandLine.arguments[1])) else {
    fatalError("Supply the path to the arXiv PDF")
}
for i in 0..<document.pageCount {
    guard let text = document.page(at: i)?.string else {
        fatalError("Missing text on page \(i + 1)")
    }
    print(text, terminator: "\u{c}")
}
